// Independent escape controls. On each fixed positive support, compute
// which coordinates have an unbounded contribution by recursion over the
// level syntax. The numerical probes never inspect that information.
import assert from 'node:assert/strict'
const range=n=>Array.from({length:n},(_,i)=>i)
const bit=i=>2**i
const zero=['c',0], c=n=>['c',n], p=i=>['p',i]
const max=(a,b)=>['m',a,b], imax=(a,b)=>['i',a,b]
const peak=xs=>xs.reduce(max,zero)
const stats={splits:0,levels:0,positive:0,supports:0,escapes:0,full:0,
  partial:0,both:0,priced:0,probes:0,late:0,seen:0,blocked:0}
let seed=22569
function rand(n) {
  seed=(Math.imul(seed,1664525)+1013904223)>>>0
  return Math.floor(n*seed/2**32)
}
function generate(u,d) {
  if (!d || !rand(5)) return rand(3)?p(rand(u)):c(rand(500))
  const a=generate(u,d-1), b=generate(u,d-1)
  return [ ['m','i','i','s'][rand(4)],a,b ]
}
function read([op,a,b],x) {
  if(op==='p') return x[a]
  if(op==='c') return a
  if(op==='s') return read(a,x)+1
  const r=read(b,x)
  if(op==='i'&&!r) return 0
  return Math.max(r,read(a,x))
}
// A distinguished bit records positivity. The low bits record the
// active input coordinates that can drive the answer to infinity.
const positive=1<<16
function slopes([op,a,b],s) {
  switch(op) {
    case 'p':return (s&bit(a))?positive|bit(a):0
    case 'c':return a?positive:0
    case 's':return positive|slopes(a,s)
    case 'm':return slopes(a,s)|slopes(b,s)
    case 'i':{const r=slopes(b,s);return r?r|slopes(a,s):0}
  }
}
function check(h,k) {
  ++stats.splits
  const d=h+k, n=d+1, U=range(n), M=range(h), J=range(k+1)
  const P=peak(range(d).map(p)), signal=p(d)
  const cell=(i,z)=>i===k?M.reduce((a,j)=>imax(a,p(j)),z):imax(z,p(h+i))
  const bits=range(bit(n)).map(s=>U.map(i=>Number(!!(s&bit(i)))))
  const literal=i=>bits[bit(i)]
  const line=(j,t)=>U.map(i=>i===d?t:Number(j===k?i<h:i===h+j))
  const fan=(j,t)=>U.map(i=>i===j?t:Number(i<h))
  // Prices in the public output have the same active slopes as peaks.
  const publicPart=max(P,peak(J.map(j=>cell(j,signal))))
  const goal=bits.map((_,s)=>slopes(publicPart,s)&(bit(n)-1))
  function test(u) {
    ++stats.levels
    const ask=x=>read(u,x)
    if(ask(bits[0])) {++stats.positive;return}
    let full=false, partial=false
    for(let s=0;s<bits.length;s++) {
      ++stats.supports
      if(goal[s]&~slopes(u,s)) {
        if((s&(bit(h)-1))===bit(h)-1) full=true
        else partial=true
      }
    }
    stats.full+=Number(full)
    stats.partial+=Number(partial)
    stats.both+=Number(full&&partial)
    stats.escapes+=Number(full||partial)
    const silent=j=>{
      const m=ask(line(j,0))
      return ask(line(j,m+1))<=m
    }
    const missed=i=>ask(literal(i))===0
    const any=range(d).some(missed)
    const direct=any||J.some(silent)
    assert.equal(direct,full||partial)
    const missing=range(d).some(i=>(h>1||i>=h)&&missed(i))
    assert.equal(missing||range(k).some(silent),partial)
    assert.equal(silent(k)||range(d).some(i=>{
      const m=ask(fan(i,1))
      return ask(fan(i,m+1))<=m
    }),full)
    if(!any) assert.equal(silent(k),full)
    const ceiling=ask(bits.at(-1))
    const fast=missed(d)?M.some(missed)||J.some(j=>ask(line(j,ceiling+1))<=ceiling):any
    assert.equal(fast,direct)
    return direct
  }
  test(P)
  test(max(signal,P))
  for(let j=0;j<240;j++) {
    const a=generate(n,4), b=generate(n,4)
    test(imax(a,p(rand(n))))
    test(max(P,imax(b,p(rand(n)))))
    test(max(a,b))
  }
  if(h===1) return
  // Delete one singleton or one active route. An initial payment can
  // be revealed below C without distinguishing any deletion.
  for(const price of [3,19,19013]) {
    const table=(js,z)=>max(P,peak(js.map(j=>cell(j,z))))
    const input=js=>max(table(J,c(price)),table(js,signal))
    const delayed=input(J), edits=[
      ...M.map(i=>imax(delayed,peak(range(d).filter(j=>i!==j).map(p)))),
      ...J.map(i=>input(J.filter(j=>i!==j)))
    ]
    ++stats.priced
    assert.equal(test(delayed),false)
    for(const e of edits) assert.equal(test(e),true)
    const seen=new Set()
    for(const x of bits) for(const t of [0,1,price-1,price,price+1]) {
      const row=x.slice(); row[d]=t
      const value=read(delayed,row)
      const changes=U.filter(i=>read(edits[i],row)!==value)
      assert.ok(changes.length<=1)
      if(changes.length) {
        seen.add(changes[0])
        if(changes[0]>=h) {assert.ok(t>price);++stats.late}
      }
      if(t<=price&&read(P,row)!==value) {assert.equal(changes.length,0);++stats.blocked}
      ++stats.probes
    }
    assert.equal(seen.size,n)
    stats.seen+=seen.size
  }
}
for(let h=1;h<=4;h++) for(let k=0;k<=3;k++) check(h,k)
if(process.argv.includes('--check')) {
  assert.deepEqual(stats,{splits:16,levels:11786,positive:3524,supports:472536,
    escapes:6881,full:5999,partial:6202,both:5320,priced:36,probes:12600,
    late:972,seen:198,blocked:7680})
}
console.log(stats)
