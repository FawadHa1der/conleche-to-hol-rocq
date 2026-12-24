// Independent numerical checks. The learners see only functions from
// valuations to naturals. Exhaustive comparisons use generator depths.
import assert from 'node:assert/strict'

const range = n => Array.from({length:n}, (_,i)=>i)
function *grid(n,b) {
  if (!n) { yield []; return }
  for (const xs of grid(n-1,b)) for (let x=0;x<=b;x++) yield [...xs,x]
}
const imax = (a,b) => b ? Math.max(a,b) : 0
let seed = 2542288
const random = n => (seed=(Math.imul(seed,1664525)+1013904223)>>>0) % n
function build(n,d) {
  if (!d || random(9)===0) {
    const i=random(n+1)
    return {depth:0, value:xs=>xs[i]??0}
  }
  const a=build(n,d-1)
  if (!random(3)) return {depth:1+a.depth, value:xs=>1+a.value(xs)}
  const b=build(n,d-1), op=random(2) ? imax : Math.max
  return {depth:Math.max(a.depth,b.depth), value:xs=>op(a.value(xs),b.value(xs))}
}
function counted(f) {
  const calls=[]
  return {ask:x=>{ calls.push(x); return f(x) },calls}
}
function identify(s,ask) {
  const c=ask(s)
  const offsets=s.map((bit,i)=>bit ? ask(s.with(i,c+1))-c : 0)
  return {c,offsets,eval:x=>Math.max(c,...x.map((z,i)=>offsets[i]? z+offsets[i]-1 : 0))}
}
function sample(s,u,ask,short=false) {
  const h=ask(s), b=Math.max(u.c,h)
  const p=s.map((bit,i)=>!bit ? 0 : u.offsets[i] ? b+1-u.offsets[i] : b+1+(short?0:h))
  const y=ask(p)
  return {cross:k=>u.c<=k && (k<h || y>b), escape:y>b+h, y}
}

const stats={rows:0,supports:0,valuations:0,cuts:0,escape:0,probes:0,marks:0,repairs:0}
for (let n=0;n<=3;n++) for (let trial=0;trial<300;trial++) {
  const u=build(n,5), v=build(n,5)
  const a=counted(u.value), b=counted(v.value), h=counted(v.value)
  const faces=new Map()
  for (const s of grid(n,1)) {
    const x=identify(s,a.ask), y=identify(s,b.ask), p=sample(s,x,h.ask)
    faces.set(String(s),{x,y,p,escape:false,cuts:range(8).map(()=>false)})
    stats.supports++
  }
  const expected=2**n+n*2**(n-1)
  assert.equal(a.calls.length,expected)
  assert.equal(b.calls.length,expected)
  assert.equal(h.calls.length,2**(n+1))
  stats.rows++
  // Clip at 8 for the first eight cuts. For gap tests, pulse to
  // 2+depth(u)+depth(v). Both transformations preserve support.
  for (const xs of grid(n,Math.max(8,2+u.depth+v.depth))) {
    const i=u.value(xs), j=v.value(xs)
    const f=faces.get(String(xs.map(x=>+(x>0))))
    assert.equal(f.x.eval(xs),i)
    assert.equal(f.y.eval(xs),j)
    if (i+v.depth<j) f.escape=true
    for (let k=i;k<Math.min(j,8);k++) f.cuts[k]=true
    stats.valuations++
  }
  for (const {p,escape,cuts} of faces.values()) {
    assert.equal(p.escape,escape)
    stats.escape+=+escape
    cuts.forEach((z,k)=>{ assert.equal(p.cross(k),z); stats.cuts++ })
  }
}

// A high probe shortened to B+1 cannot distinguish this pair on
// any binary support. Only the second level can escape.
const u=([x])=>x, v=([x])=>1+x, w=([x,y])=>Math.max(1+x,imax(y,x))
for (const s of grid(2,1)) {
  const p=identify(s,u)
  assert.equal(v(s),w(s))
  assert.equal(sample(s,p,v,true).y,sample(s,p,w,true).y)
  assert.equal(sample(s,p,v).escape,false)
  assert.equal(sample(s,p,w).escape,s.every(Boolean))
}
// Taking maxima across different supports can lose feasibility.
assert.deepEqual([[3,0],[1,1],[3,1]].map(x=>imax(...x)<=1),[true,true,false])

// Evaluate the nested imax terms of the lower bound directly.
for (let d=1;d<=5;d++) {
  const words=[...grid(d,1)].filter(w=>w.some(Boolean)&&!w.every(Boolean))
  const repairs=new Set()
  for (const xs of grid(d,d+1)) {
    const peak=Math.max(...xs)
    const x=xs.reduce((a,z)=>Math.max(a,imax(a+1,z)),peak)
    assert.equal(x,peak+xs.filter(Boolean).length)
    for (const t of [0,d+1,3*d+3]) {
      const y=Math.max(d,x,xs.reduce(imax,t))
      assert.ok(x>d||y<=d)
      stats.probes++
      words.forEach((word,i)=>{
        const z=xs.reduce((a,r,j)=>word[j] ? imax(a+1,r) : a,1+peak)
        if (z>y) assert.deepEqual(xs.map(a=>+(a>0)),word)
        if (x<=d && z>d) repairs.add(i)
        stats.marks++
      })
    }
  }
  assert.equal(repairs.size,2**d-2)
  stats.repairs+=repairs.size
}
console.log(stats)
if (process.argv.includes('--check')) {
  assert.deepEqual(stats,{rows:1200,supports:4500,valuations:247522,cuts:36000,
    escape:1006,probes:54741,marks:1569408,repairs:52})
}
