import { readFileSync } from "node:fs";
import { bountyTools, handleBountyMcp } from "../src/bountyMcp.js";
import { ACTIVE_VAULT, resolveVault, routeTools, publicPin } from "../src/vaultRelease.js";
import rounds from "../src/roundsMcp.js";

const w = {};
new Function("window",readFileSync(new URL("../config.js",import.meta.url),"utf8"))(w);
const { api, markets, verify, verifyMin } = w.LPM;
const release = resolveVault(ACTIVE_VAULT,api);
const https = xs => [...new Set((xs || []).filter(u => u.startsWith("https://")))];
const nodes = [...https(verify?.devnet),...https(verify?.["mainnet-beta"])];
const archive = !release && bountyTools({api,pins:markets,verify:{devnet:https(verify?.devnet)},verifyMin,cluster:"devnet",
  fetchFn:(...args)=>fetch(...args)});
const main = release && bountyTools({api:release.api,cluster:release.cluster,remote:release,
  pins:{[release.cluster]:{program:release.market,config:release.config,mint:publicPin(release).mint}},
  verify:{[release.cluster]:https(verify?.[release.cluster])},verifyMin:{[release.cluster]:2},
  fetchFn:(...args)=>fetch(...args)});
const bounty = routeTools(archive,release,main);
// The bug bounty round tools (also on leanclient.app/mcp), answered in Lean MCP's shape.
const schema = (name,description,properties={},required=[]) => ({name,description,
  inputSchema:{type:"object",properties,required,additionalProperties:false},
  annotations:{readOnlyHint:true,destructiveHint:false,idempotentHint:true,openWorldHint:true}});
const reject = () => { throw new RangeError("Invalid arguments"); };
const round = rounds({schema,addr:{type:"string",pattern:"^[1-9A-HJ-NP-Za-km-z]{32,44}$"},site:"https://leanclient.app",
  vaultApi:"https://vault-api-production-0901df16.up.railway.app/api",reject});
const tools = {...bounty,list:()=>[...bounty.list(),...round.tools],
  async call(name,a={}) {
    const spec = round.tools.find(t=>t.name===name);
    if (!spec) return bounty.call(name,a);
    try {
      const own = k => Object.prototype.hasOwnProperty.call(spec.inputSchema.properties,k);
      if (!a || typeof a!=="object" || Array.isArray(a) || Object.keys(a).some(k=>!own(k)) ||
          spec.inputSchema.required.some(k=>!Object.prototype.hasOwnProperty.call(a,k))) reject();
      const data = await round.call(name,a); return {content:[{type:"text",text:JSON.stringify(data)}],structuredContent:data}; }
    catch (e) { return {isError:true,content:[{type:"text",text:e instanceof RangeError ? "Invalid arguments. Check the tool's input schema." : "Rounds service unavailable. Retry later."}]}; }
  }};
const origin = "https://proofs.leanclient.app";
export default function handler(req,res) {
  return serveBountyMcp(tools,req,res);
}
export async function serveBountyMcp(tools,req,res) {
  res.setHeader("Cache-Control","no-store");
  res.setHeader("X-Content-Type-Options","nosniff");
  const fail = (status,code,message) => res.status(status).json({jsonrpc:"2.0",id:null,error:{code,message}});
  if (req.headers.origin && req.headers.origin !== origin) return fail(403,-32600,"Origin refused");
  if (req.method !== "POST") { res.setHeader("Allow","POST"); return res.status(405).end(); }
  if (!/^application\/json(?:;|$)/i.test(req.headers["content-type"] || "")) return fail(415,-32600,"Expected JSON");
  const version = req.headers["mcp-protocol-version"];
  if (version && !["2025-11-25","2025-06-18","2025-03-26","2024-11-05"].includes(version)) return fail(400,-32600,"Unsupported protocol");
  let msg = req.body;
  try {
    const raw = typeof msg === "string" ? msg : JSON.stringify(msg);
    const size = Buffer.byteLength(raw);
    if (size > 3 << 20) return fail(413,-32600,"Request too large");
    msg = JSON.parse(raw);
    if (size > 32768 && !(msg?.method === "tools/call" && msg.params?.name === "reveal_submission"))
      return fail(413,-32600,"Request too large");
  } catch { return fail(400,-32700,"Invalid JSON"); }
  if (msg?.jsonrpc !== "2.0" || typeof msg.method !== "string" ||
      ("id" in msg && !["string","number"].includes(typeof msg.id)) || String(msg.id).length > 256)
    return fail(400,-32600,"Invalid request");
  try {
    const out = await handleBountyMcp(tools,msg);
    if (!out) return res.status(202).end();
    const body = JSON.stringify(out);
    if (nodes.some(url => body.includes(url)) || /https?:[^"\s]*helius|[?&]api[-_]?key=/i.test(body))
      return fail(500,-32603,"Content withheld");
    return res.status(200).json(out);
  } catch { return fail(500,-32603,"Tool unavailable"); }
}
