// Finite controls for the height of total-collapse probes.
// Run with node signalheight.mjs --check. No imports from the proof.
import assert from 'node:assert/strict'

const range=n=>Array.from({length:n},(_,i)=>i)
const im=(a,b)=>b ? Math.max(a,b) : 0
const peak=xs=>Math.max(0,...xs)
const depths=new WeakMap()
function term(d,u) {
  depths.set(u,d)
  return u
}
const depth=u=>depths.get(u)
const num=n=>term(n,()=>n)
const variable=i=>term(0,x=>x[i]??0)
const shift=(u,d)=>term(depth(u)+d,x=>u(x)+d)
const max=(u,v)=>term(Math.max(depth(u),depth(v)),x=>Math.max(u(x),v(x)))
const imax=(u,v)=>term(Math.max(depth(u),depth(v)),x=>im(u(x),v(x)))
const join=is=>is.map(variable).reduce(max,num(0))
const gate=(is,u)=>is.map(variable).reduce(imax,u)
const stats={pairs:0,low:0,extra:0,separated:0,scanned:0,total:0,misses:0}

let seed=193733
function pick(n) {
  seed=(Math.imul(seed,1664525)+1013904223)>>>0
  return Math.floor(seed*n/2**32)
}
function grid(U,values) {
  let rows=[[]]
  for (let i=0;i<U;++i) rows=rows.flatMap(xs=>values.map(v=>xs.concat(v)))
  return rows
}
function price(xs) {
  const weight=xs.filter(Boolean).length
  return weight ? peak(xs)+weight+1 : 0
}

// Modified PeakStatic pair. The first marker contributes x_0+D
// inside the gate, so enabling it forces a price of at least D+1.
function obstruction(h,k,D) {
  ++stats.pairs
  const d=h+k,U=d+1,c=U+2,q=D+2
  const markers=range(h), outside=range(k).map(i=>i+h), signal=variable(d)
  const free=max(max(join(range(d)),imax(signal,join(outside))),gate(markers,shift(variable(0),D)))
  const charged=max(free,gate(markers,signal))
  assert.equal(depth(free),D)
  assert.equal(depth(charged),D)
  for (const x of grid(U,range(q))) {
    assert.equal(free(x),charged(x))
    ++stats.low
  }
  // Only the signal height needs a bound. Allow tall, simultaneous
  // ordinary peaks and unused parameters beyond the scoped prefix.
  for (let trial=0;trial<500;++trial) {
    const xs=range(d).map(()=>pick(3) ? pick(2**30) : 0).concat(pick(q),pick(2**30))
    assert.equal(free(xs),charged(xs))
    ++stats.extra
  }
  const witness=range(U).map(i=>i===d ? q : Number(i<h))
  assert.equal(free(witness),q-1)
  assert.equal(charged(witness),q)
  ++stats.separated

  // Direct public-output cut and gap scan, with no line tests.
  const high=2**20
  const full=(1<<(c+1))-1
  let hits=0, escape=false
  for (const x of grid(U,[...range(c+2),high])) {
    const m=x.slice(0,h)
    const v=Math.max(c-1,price(m),im(price(x),peak(x.slice(h,d))),m.reduce(im,c),m.reduce(im,x[d]))
    const a=free(x), end=Math.min(v,c+1)
    if (a<end) hits|=(1<<end)-(1<<a)
    if (v>a+c) escape=true
    assert.ok(v<=charged(x)+c)
    ++stats.scanned
  }
  assert.ok(escape)
  assert.equal(hits===full,d>1 || D<=2)
  if (hits===full) ++stats.total
  else {
    // At width two the modified gate can lose the lower cut.
    assert.equal(h,1)
    assert.equal(k,0)
    assert.equal(hits&(1<<3),0)
    ++stats.misses
  }
}
for (let U=2;U<=4;++U) for (let h=1;h<U;++h)
  for (const D of [0,1,2,3,7,14]) obstruction(h,U-h-1,D)

const small={terms:0,positive:0,line:0,axis:0,padded:0,rows:0,overTall:0}
function random(D,t) {
  if (!t || !pick(4)) return pick(4) ? variable(pick(2)) : num(pick(D+1))
  if (D && !pick(4)) {
    const n=1+pick(D)
    return shift(random(D-n,t-1),n)
  }
  return (pick(2) ? max : imax)(random(D,t-1),random(D,t-1))
}

// Width two has an absolute height bound from the cut at 3.
// At x_0=0 the public output is 3. A hit at that cut therefore
// requires x_0>0. Hence a constant line with price >3 cannot suffice.
const tiny=grid(2,[...range(6),2**20]).map(x=>{
  const [m,t]=x
  return {x,v:Math.max(3,price([m]),im(4,m),im(t,m))}
})
function tinyScan(u) {
  const hits=[false,false,false,false,false]
  let escape=false
  for (const {x,v} of tiny) {
    const a=u(x)
    for (let n=0;n<hits.length;++n) if (a<=n && n<v) hits[n]=true
    if (v>a+4) escape=true
  }
  return hits.every(Boolean) && escape
}
function two(u,D) {
  const q=Math.min(4,D+2)
  if (u([1,q])<q) {
    ++small.line
    return u([])===0
  }
  ++small.axis
  return u([1])===0
}

for (const D of [0,1,2,3,7,14,256,1024]) {
  const q=Math.min(4,D+2)
  const pad=u=>max(u,imax(num(D),num(0)))
  const m=variable(0), t=variable(1)
  const free=pad(imax(shift(m,q-2),m))
  const charged=pad(max(free,imax(t,m)))
  assert.equal(depth(free),D)
  assert.equal(depth(charged),D)
  for (const x of grid(2,range(q))) {
    assert.equal(free(x),charged(x))
    ++small.rows
  }
  assert.equal(free([1,q]),q-1)
  assert.equal(charged([1,q]),q)
  assert.ok(tinyScan(free))
  assert.ok(!tinyScan(charged))
  ++small.padded
  for (const u of [free,charged,...range(1000).map(()=>random(D,5))]) {
    assert.ok(depth(u)<=D)
    const oracle=tinyScan(u)
    assert.equal(two(u,D),oracle)
    ++small.terms
    if (oracle) ++small.positive
    // Merely increasing the threshold past four can accept expensive lines.
    if (u([1,D+2])<D+2 && u([])===0 && !oracle) ++small.overTall
  }
}
console.log(JSON.stringify({stats,small}))
if (process.argv.includes('--check')) {
  assert.deepEqual(stats,{
    pairs:36,low:229714,extra:18000,separated:36,scanned:124536,total:33,misses:3
  })
  assert.deepEqual(small,{
    terms:8016,positive:2306,line:1468,axis:6548,padded:8,rows:109,overTall:20
  })
}
