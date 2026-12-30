import assert from "node:assert/strict";
import {inspectModelCode} from "../src/lpProgramCode.js";

// Header and one PT_LOAD for a sectionless SIMD-0189 program returning zero.
// This fixture is also usable directly with LiteSVM.add_program.
export const minimal = Buffer.from([
  "7f454c46020101000000000000000000", "0300f700010000000000000001000000",
  "40000000000000000000000000000000", "03000000400038000100000000000000",
  "01000000010000007800000000000000", "00000000010000000000000001000000",
  "10000000000000001000000000000000", "0800000000000000",
  "b7000000000000009500000000000000",
].join(""), "hex");
const simple = {version:3, offset:120, count:2, opcodes:[183,149], noCpi:true};
assert.deepEqual(inspectModelCode(minimal), simple);
assert.deepEqual(inspectModelCode(Buffer.concat([minimal, Buffer.alloc(40)])), simple);
assert.deepEqual(inspectModelCode(Buffer.concat([Buffer.alloc(45),minimal]).subarray(45)), simple);
const reject = image => assert.equal(inspectModelCode(image), null);
function changed(image, index, value) {
  const copy = Buffer.from(image);
  copy[index] = value ?? (copy[index] ^ 1);
  return copy;
}
for (const bad of [null, undefined, {}, [], minimal.buffer, Buffer.alloc(0), Buffer.alloc(10*1024*1024+1)]) reject(bad);
for (let i=0; i<minimal.length; i++) reject(minimal.subarray(0,i));
for (let i=0; i<120; i++) reject(changed(minimal,i));
for(const byte of [10,15,0x10])reject(changed(minimal,121,byte));
reject(changed(changed(minimal,120,0xbf),121,0xb0));
reject(changed(changed(minimal,120,0xbf),124));
for(const index of [122,123,128,129,130,131,132,133,134,135])reject(changed(minimal,index));
reject(Buffer.concat([minimal,Buffer.from([0x85])]));
for(const version of [0,1,2,4,255])reject(changed(minimal,48,version));
for(const field of [24,32,40,72,80,88,96,104]){
  const image=Buffer.from(minimal);
  image.fill(255,field,field+8);
  reject(image);
}
function program(ops){
  const image=Buffer.alloc(120+8*ops.length);
  minimal.copy(image,0,0,120);
  image.writeBigUInt64LE(BigInt(ops.length*8),96);
  image.writeBigUInt64LE(BigInt(ops.length*8),104);
  ops.forEach((op,i)=>image[120+i*8]=op);
  return image;
}
// LeanSVM emits aligned section metadata, sometimes with a read-only segment.
function withSections(ro){
  const strings=Buffer.from(ro?"\0.rodata\0.text\0.shstrtab\0":"\0.text\0.shstrtab\0");
  const phnum=ro?2:1, text=ro?192:120, shoff=text+16+Math.ceil(strings.length/8)*8;
  const image=Buffer.alloc(shoff+64*(phnum+2));
  minimal.copy(image,0,0,64);
  image.writeBigUInt64LE(BigInt(shoff),40);
  image[56]=phnum; image[58]=64; image[60]=phnum+2; image[62]=phnum+1;
  if(ro){
    image[64]=1; image[68]=4; image[72]=176;
    image[96]=16; image[104]=16; image[112]=8;
    image[184]=0x85; // bytes in read-only data are not instructions
  }
  const codeHeader=ro?120:64;
  minimal.copy(image,codeHeader,64,120);
  image[codeHeader+8]=text;
  minimal.copy(image,text,120);
  strings.copy(image,text+16);
  function section(index,name,type,flags,address,off,size,align){
    const h=shoff+index*64;
    image[h]=strings.indexOf(name); image[h+4]=type; image[h+8]=flags;
    image.writeBigUInt64LE(address,h+16);
    image.writeBigUInt64LE(BigInt(off),h+24);
    image.writeBigUInt64LE(BigInt(size),h+32);
    image[h+48]=align;
  }
  if(ro)section(1,".rodata",1,2,0n,176,16,8);
  section(phnum,".text",1,6,0x100000000n,text,16,8);
  section(phnum+1,".shstrtab",3,0,0n,text+16,strings.length,1);
  return {image,text,shoff};
}
for(const ro of [false,true]){
  const {image,text,shoff}=withSections(ro);
  assert.deepEqual(inspectModelCode(image),{...simple,offset:text});
  for(let i=text+16;i<image.length;i++)reject(changed(image,i));
  reject(changed(image,text,0x85));
  reject(changed(image,shoff+64+4,9)); // SHT_REL
  if(ro){
    reject(changed(image,68,1));
    reject(changed(image,124,4));
    reject(changed(image,128,176));
  }
}

const invoke=0xa22b9c85;
function syscall(hash,dead=false) {
  const image=program(dead?[0x95,0x85,0x95]:[0x85,0x95]);
  image.writeUInt32LE(hash,dead?132:124);
  return image;
}
for(const hash of [0x207559bd,0x5c2a3178,0x52ba5096,0x7ef088ca,0x717cc4a3,
  0x3770fb22,0x5fdcde31,0x11f49d86,0xd56b5fe9,invoke]){
  for(const dead of [false,true]){
    const image=syscall(hash,dead);
    assert.equal(inspectModelCode(image).noCpi,hash!==invoke);
  }
}
for(const hash of [0,0xffffffff,0xd7449092,invoke-1]){
  reject(syscall(hash));
  reject(syscall(hash,true));
}
reject(changed(syscall(invoke),121,0x20)); // unrecognized call convention
reject(changed(syscall(invoke),121,0x10)); // invalid relative call target
reject(changed(syscall(invoke),121,1));    // reserved call operands
reject(changed(syscall(invoke),122,1));
for(const op of [0x8d,0x86,0x8e,0x9d,0x96,0xd4,0xdc,0x00,0xe7,0xff]){
  reject(program([0x95,op,0x95]));
}
const direct=program([0x85,0x95,0x85,0x95]);
direct[121]=0x10;
direct.writeInt32LE(1,124);
direct.writeUInt32LE(invoke,140);
assert.equal(inspectModelCode(direct).noCpi,false);
direct.writeUInt32LE(0x207559bd,140);
assert.equal(inspectModelCode(direct).noCpi,true);
direct.writeInt32LE(-2,124);
reject(direct);

const memory=program([0x18,0,0x7b,0x79,0x72,0x71,0x1e,0x15,0x05,0x95]);
memory.writeUInt32LE(invoke,132); // LDDW high half, no syscall
memory[137]=0x0a; // stack store via r10
memory[145]=0xa1; // load from r10 into r1
assert.deepEqual(inspectModelCode(memory),{
  version:3,offset:120,count:10,noCpi:true,opcodes:[24,0,123,121,114,113,30,21,5,149],
});
reject(changed(memory,24,8)); // entry in LDDW continuation
reject(changed(memory,128,0x85)); // hidden call in LDDW continuation
reject(changed(memory,129,0x10));
reject(changed(memory,137,0xb0));
reject(changed(memory,145,0xaa));
reject(program([0x18]));
for(const op of [0x05,0x15,0x16,0x85]){
  const image=program([op,0x18,0,0x95]);
  if(op===0x85)image[121]=0x10;
  const pos=op===0x85?124:122;
  for(const delta of [-2,1,3]){
    if(op===0x85)image.writeInt32LE(delta,pos);
    else image.writeInt16LE(delta,pos);
    reject(image);
  }
}
for(const op of [0x37,0x94,0x97,0x34,0x8f]) reject(program([op,0x95]));
reject(changed(program([0x67,0x95]),124,64));
reject(changed(program([0x74,0x95]),124,32));
assert.equal(inspectModelCode(program([...Array(4096).fill(0xb7),0x95])).count,4097);
console.log("LP code profile checks passed");
