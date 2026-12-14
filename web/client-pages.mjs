// Standalone entries for the main domain. Reuse the same application, assets,
// account readers and signing paths as the existing Launch and Proofs sites.
import {readFile,writeFile} from "node:fs/promises";

// Hosted functions read config.js. Only the separate, domain-restricted
// browser configuration may enter dist. Local builds keep the placeholder.
const server=await readFile("config.js","utf8");
const browser=server.includes("__MAINNET_RPC__") ? server : await readFile("browser-config.js","utf8");
if (!server.includes("__MAINNET_RPC__") && (browser===server || browser.includes("__MAINNET_RPC__")))
  throw Error("A separate browser RPC is required for production.");
await writeFile("dist/config.js",browser);

const app=await readFile("dist/index.html","utf8");
import {clientPage} from "./src/clientPage.js";
for (const page of ["presales","proofs"])
  await writeFile("dist/client-"+page+".html",clientPage(app,page==="presales"));

// The unified agent hub links to both specialist references. Preserve MCP
// commands and server URLs in the examples, changing only site navigation.
for (const [section,file] of [["presales","agents"],["proofs","proof-agents"]]) {
  const html=(await readFile("dist/"+file+".html","utf8"))
    .replaceAll('href="/"', 'href="/'+section+'"')
    .replaceAll('href="/check"', 'href="/presales/check"')
    .replaceAll('href="https://proofs.leanclient.app/agents"','href="https://leanclient.app/agents/proofs"')
    .replaceAll('href="https://launch.leanclient.app/"','href="/presales"')
    .replaceAll('href="https://amm.leanclient.app/"','href="/"')
    .replace(/(src|href)="\/(theme\.js|(?:proof-)?agents\.js|proof-agents\.css|ui\.css|logo\.svg)"/g,'$1="/proof-assets/$2"');
  await writeFile("dist/client-agents-"+section+".html",html);
}
