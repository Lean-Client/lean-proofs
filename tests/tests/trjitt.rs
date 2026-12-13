//! Deserialize the same aligned bytes fed to trjitt and run the instruction
//! in a fresh LiteSVM. Synthetic signer bits only. No keys or RPC.
use litesvm::LiteSVM;
use sha2::{Digest, Sha256};
use solana_account::Account;
use solana_address::Address;
use solana_clock::Clock;
use solana_instruction::{account_meta::AccountMeta, Instruction};
use solana_message::Message;
use solana_transaction::Transaction;
use std::{fs, path::Path, process::Command};

fn take<const N: usize>(s: &mut &[u8]) -> [u8; N] {
    let (a, b) = s.split_at(N);
    *s = b;
    a.try_into().unwrap()
}

fn unpack(mut bytes: &[u8]) -> (Instruction, Vec<Account>) {
    let count = u64::from_le_bytes(take(&mut bytes));
    assert_eq!(count, 4);
    let mut accounts = Vec::new();
    let mut initial = Vec::new();
    for _ in 0..count {
        let [dup, signer, writable, executable] = take(&mut bytes);
        assert_eq!((dup, executable), (255, 0));
        let original_size = u32::from_le_bytes(take(&mut bytes));
        let pubkey = Address::new_from_array(take(&mut bytes));
        let owner = Address::new_from_array(take(&mut bytes));
        let lamports = u64::from_le_bytes(take(&mut bytes));
        let size = u64::from_le_bytes(take(&mut bytes)) as usize;
        assert_eq!(size, original_size as usize);
        let data = bytes[..size].to_vec();
        bytes = &bytes[size.next_multiple_of(8) + 10240..];
        let rent_epoch = u64::from_le_bytes(take(&mut bytes));
        accounts.push(AccountMeta {
            pubkey,
            is_signer: signer == 1,
            is_writable: writable == 1,
        });
        initial.push(Account {
            lamports,
            data,
            owner,
            executable: false,
            rent_epoch,
        });
    }
    let n = u64::from_le_bytes(take(&mut bytes)) as usize;
    let data = bytes[..n].to_vec();
    let program_id = Address::new_from_array(bytes[n..].try_into().unwrap());
    (
        Instruction {
            program_id,
            accounts,
            data,
        },
        initial,
    )
}

#[test]
fn compare_elf_account_transitions() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
    let dir = root
        .join("tests/target")
        .join(format!("trjitt-{}", std::process::id()));
    let status = Command::new("python3")
        .args(["-I", "-B", "tests/trjitt/vectors.py"])
        .arg(&dir)
        .current_dir(root)
        .status()
        .unwrap();
    assert!(status.success());
    let manifest = fs::read_to_string(dir.join("manifest")).unwrap();
    assert_eq!(manifest, include_str!("../trjitt/manifest"));
    for line in manifest.lines() {
        let parts: Vec<_> = line.split_whitespace().collect();
        let [name, file, code, input_hash, output_hash] = parts.as_slice() else {
            panic!("invalid manifest")
        };
        let read = |suffix: &str, hash: &str| {
            let b = fs::read(dir.join(format!("{name}.{suffix}"))).unwrap();
            assert_eq!(format!("{:x}", Sha256::digest(&b)), hash);
            unpack(&b)
        };
        let (ix, before) = read("in", input_hash);
        let (expected_ix, after) = read("out", output_hash);
        assert_eq!(ix, expected_ix);

        let mut svm = LiteSVM::new().with_sigverify(false);
        svm.set_sysvar(&Clock {
            slot: 1,
            ..Clock::default()
        });
        svm.add_program(ix.program_id, &fs::read(root.join(file)).unwrap())
            .unwrap();
        for (m, a) in ix.accounts.iter().zip(before) {
            svm.set_account(m.pubkey, a).unwrap();
        }
        let payer = Address::new_unique();
        svm.set_account(
            payer,
            Account {
                lamports: 100_000_000,
                ..Account::default()
            },
        )
        .unwrap();
        let msg = Message::new_with_blockhash(
            std::slice::from_ref(&ix),
            Some(&payer),
            &svm.latest_blockhash(),
        );
        let res = svm.send_transaction(Transaction::new_unsigned(msg));
        if *code == "0" {
            res.unwrap_or_else(|e| panic!("{name} failed: {:?}", e.err));
        } else {
            assert_eq!(
                format!("{:?}", res.unwrap_err().err),
                format!("InstructionError(0, Custom({code}))"),
                "{name}"
            );
        }
        for (meta, want) in ix.accounts.iter().zip(after) {
            let got = svm.get_account(&meta.pubkey);
            if want.lamports == 0 {
                // LiteSVM purges closed accounts after return. trjitt checks
                // the zeroed buffer before this runtime cleanup.
                assert!(got.is_none() || got.unwrap().lamports == 0, "{name}");
            } else {
                let got = got.unwrap();
                assert_eq!(got.lamports, want.lamports, "{name}");
                assert_eq!(got.data, want.data, "{name}");
                assert_eq!(got.owner, want.owner, "{name}");
                assert_eq!(got.executable, want.executable, "{name}");
            }
        }
        println!("{name}: LiteSVM matched expected return {code} and account state");
    }
    fs::remove_dir_all(dir).unwrap();
}
