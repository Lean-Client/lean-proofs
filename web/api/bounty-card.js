// Serve the same application to visitors and unfurlers, with a small server-rendered head.
// No wallet, RPC credentials or browser code are involved in constructing a preview.
import {readFileSync} from "node:fs";
import {ACTIVE_VAULT} from "../src/vaultRelease.js";
import {DEV} from "../src/devnet.js";
import {isKey} from "../src/market.js";
import {clientPage} from "../src/clientPage.js";
import {bountyImage} from "../src/bountyImage.js";

const html=readFileSync(new URL("../index.html",import.meta.url),"utf8");
const clientHtml=clientPage(html,false);
const short=id=>id.slice(0,6)+"…"+id.slice(-5);
const escape=text=>String(text).replace(/[<>&"']/g,ch=>({"<":"&lt;",">":"&gt;","&":"&amp;",'"':"&quot;","'":"&#39;"})[ch]);
const clean=text=>typeof text==="string" ? [...text.replace(/[\p{Cc}\p{Cf}]/gu," ").replace(/\s+/gu," ").trim()].slice(0,120).join(""):"";
function amountOf(b) {
  if (!b || !/^[1-9]\d{0,19}$/.test(b.reward) || !["sol","lean"].includes(b.kind)) return "";
  const decimals=b.kind==="sol"?9:6, digits=String(b.reward).padStart(decimals+1,"0");
  const fraction=digits.slice(-decimals).replace(/0+$/,"");
  return digits.slice(0,-decimals)+(fraction?"."+fraction:"")+(b.kind==="sol"?" SOL":" LEAN");
}
export function describe(address,b,dev=false) {
  const network=dev?"Devnet":"Mainnet";
  const amount=amountOf(b);
  const title=clean(b?.statement?.title)||"Solana proof bounty "+short(address);
  const badge=b?.closed?.how==="released"?"Paid":b?.closed||b?.state==="closed"?"Closed":
    b?.state==="awarded"?"Awarded":b?.state==="open" && b.chain_state==="open" && !b.superseded &&
    Number(b.expiry)>Date.now()/1000?"Open":"Details";
  const subject=b?.program_id && isKey(b.program_id)?" for "+short(b.program_id):"";
  const caption=(dev?"Devnet · ":"")+(amount?amount+" · ":"")+title+" | Lean Client";
  const description=[dev?"Solana devnet, test funds only":"Solana mainnet",badge,amount].filter(Boolean).join(" · ")+
    ". Review the statement, submissions and checker decisions"+subject+".";
  return {title,network,badge,amount,short:short(address),caption,description};
}
export function renderCardPage(page,card,url,image) {
  const alt=card.network+" · "+card.badge+" · "+card.caption;
  const tags={
    "og:type":"website","og:site_name":"Lean Client","og:title":card.caption,"og:url":url,
    "og:description":card.description,"og:image":image,"og:image:alt":alt,"og:image:type":"image/png",
    "og:image:width":"1200","og:image:height":"630","twitter:card":"summary_large_image",
    "twitter:title":card.caption,"twitter:description":card.description,"twitter:image":image,"twitter:image:alt":alt
  };
  const metadata=Object.entries(tags).map(([key,value])=>'<meta '+(key.startsWith("og:")?'property':'name')+
    '="'+key+'" content="'+escape(value)+'">').join("\n");
  return page.replace(/<meta (?:name="(?:description|twitter:[^"]+)"|property="og:[^"]+") [^>]*>\n?/g,"")
    .replace(/<title>[^<]*<\/title>/,()=>'<title>'+escape(card.caption)+'</title>\n<link rel="canonical" href="'+url+
      '">\n<meta name="description" content="'+escape(card.description)+'">\n'+metadata);
}

async function lookup(target,address) {
  try {
    const r=await fetch(target.api+"/api/bounties/"+address,{redirect:"error",signal:AbortSignal.timeout(2600)});
    if (!r.ok) return null;
    const b=await r.json();
    if (b?.address===address && b.market===target.market) return b;
  } catch { /* Keep the page accessible during an index outage. */ }
  return null;
}

export default async function handler(req,res) {
  if (!["HEAD","GET"].includes(req.method)) return res.status(405).end();
  const {card,view}=req.query;
  if (typeof card!=="string" || !/^[1-9A-HJ-NP-Za-km-z]{32,44}$/.test(card) || !isKey(card) ||
      !["client","proofs","devnet","main-image","devnet-image"].includes(view)) return res.status(404).end();
  const dev=view.startsWith("devnet"), client=view==="client", image=view.endsWith("-image");
  const row=await lookup(dev?DEV:ACTIVE_VAULT,card);
  const info=describe(card,row,dev);
  const host=client?"https://leanclient.app":"https://proofs.leanclient.app";
  const prefix=dev?"/devnet":"";
  const canonical=host+prefix+"/bounties/"+card;
  const src="https://proofs.leanclient.app"+prefix+"/bounty-cards/"+card+".png";
  res.setHeader("X-Content-Type-Options","nosniff");
  res.setHeader("Cache-Control",row?"public, max-age=0, s-maxage=45, stale-while-revalidate=90":"no-store");
  res.setHeader("Content-Type",image?"image/png":"text/html; charset=utf-8");
  if (dev) res.setHeader("X-Robots-Tag","noindex");
  if (req.method==="HEAD") return res.status(200).end();
  const body=image?bountyImage(info):renderCardPage(client?clientHtml:html,info,canonical,src);
  res.status(200).end(body);
}
