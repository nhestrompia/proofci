import { corpus } from './gen_corpus.mjs';
const spacing=(x,d)=>{const t=x/d;return t>0n?t:1n};
const pricing=(x,d)=>{const t=spacing(x,d);return [x-(x%t),t]};
for (const [seed,name,fn] of [[1,'pricing',pricing],[2,'spacing',spacing]]) {
 let count=0,first=null;
 for (const x of corpus(seed)) {
   const b=fn(x,100n), h=fn(x,99n);
   const same=Array.isArray(b)?b.every((v,i)=>v===h[i]):b===h;
   if(!same){count++;if(!first)first=[x,b,h]}
 }
 console.log(name,count,first?.map(x=>Array.isArray(x)?x.map(String):String(x)));
}
