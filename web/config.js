// Where the page reads from: the backend (server/, on Railway once deployed). Everything else (program ids, the
// official config, the checker key, the environments) comes from its /api/config.
window.LPM = {
  site: "https://proofs.leanclient.app",
  api: "", // Local devnet fixture only. The deployed site uses the mainnet-vault branch.
  cluster: "devnet",
  // the published record log begins here (unix time): the watchdog checks the Awards from then on. The devnet
  // config's Awards before it were made by test runs against a local backend.
  watchFrom: 1796783000,
};
