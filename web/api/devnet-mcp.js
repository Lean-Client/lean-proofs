// A separate, fixed handler. No argument or header switches the mainnet toolset.
import {readFileSync} from "node:fs";
import {bountyTools} from "../src/bountyMcp.js";
import {DEV,devMarket} from "../src/devnet.js";
import {serveBountyMcp} from "./bounty-mcp.js";
const w={};
new Function("window",readFileSync(new URL("../config.js",import.meta.url),"utf8"))(w);
const tools=bountyTools({devnet:true,api:DEV.api,cluster:DEV.cluster,pins:{devnet:devMarket},
  verify:{devnet:[...w.LPM.verify.devnet.filter(url=>url.startsWith("https://")),DEV.api+"/api/rpc"]},
  verifyMin:{devnet:1},fetchFn:(...args)=>fetch(...args)});
export default function handler(req,res) {
  return serveBountyMcp(tools,req,res);
}
