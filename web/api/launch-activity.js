import { launchActivity, containsEndpoint } from "../src/hostedLaunch.js";
import { address } from "../src/launchActivity.js";

export default async function handler(req,res){
  res.setHeader("Access-Control-Allow-Origin","https://leanclient.app");
  res.setHeader("Cache-Control","no-store");
  if(req.method!=="GET"){res.setHeader("Allow","GET");return res.status(405).end();}
  const sale=req.query?.presale;
  if(Object.keys(req.query||{}).length!==1||!address(sale))
    return res.status(400).json({error:"Provide a single mainnet sale address."});
  try{
    const report=await launchActivity(sale);
    if(containsEndpoint(JSON.stringify(report)))throw Error();
    res.setHeader("Cache-Control","public, max-age=8, s-maxage=30");
    return res.status(200).json(report);
  }catch{return res.status(503).json({error:"No recent verified activity snapshot. Try again later."});}
}
