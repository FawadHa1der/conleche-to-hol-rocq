// Independent finite experiments. One interpreter evaluates level syntax
// on a grid. The other propagates maxima of affine terms on each of four
// zero patterns. Neither reads proof objects or the LeanPort checkout.
import assert from 'node:assert/strict'

const seq = n => Array.from({length:n}, (_,i) => i)
const zero = {op:'0', d:0}
const x = {op:'x', d:0}, y = {op:'y', d:0}
const succ = l => ({op:'s', l, d:l.d+1})
const binary = op => (l,r) => ({op,l,r,d:Math.max(l.d,r.d)})
const max = binary('m'), imax = binary('i')
const number = n => n === 0 ? zero : succ(number(n-1))

function value(e,a,b) {
  switch (e.op) {
    case '0': return 0
    case 'x': return a
    case 'y': return b
    case 's': return 1+value(e.l,a,b)
    case 'i': if (value(e.r,a,b) === 0) return 0
    // fall through
    case 'm': return Math.max(value(e.l,a,b),value(e.r,a,b))
    default: throw Error(e.op)
  }
}

// On one pattern a level is max(c, x+i, y+j). Dropped variables
// have offset -Infinity. Variables in the pattern range over [1,infinity).
const off = -Infinity
function affine(e,mask) {
  const nil = [0,off,off]
  switch (e.op) {
    case '0': return nil
    case 'x': return mask & 1 ? [off,0,off] : nil
    case 'y': return mask & 2 ? [off,off,0] : nil
    case 's': return affine(e.l,mask).map(z => z+1)
  }
  const l=affine(e.l,mask), r=affine(e.r,mask)
  if (e.op === 'i' && r[0] === 0 && r[1] === off && r[2] === off) return nil
  return l.map((v,i) => Math.max(v,r[i]))
}

function attainable([c,i,j],[d,k,l],b) {
  // Feasible box, then optimize the output separately per variable.
  if (Math.max(c,i+1,j+1)>b) return false
  return d>b || k>i || l>j
}
function unbounded(u,v) {
  return [1,2].some(i => u[i] === off && v[i] !== off)
}

const bySize = [[],[zero,x,y]]
const size = 5
for (let n=2;n<=size;n++) {
  const es=bySize[n-1].map(succ)
  for (let i=1;i<n-1;i++) for (const a of bySize[i]) for (const b of bySize[n-1-i]) {
    es.push(max(a,b),imax(a,b))
  }
  bySize.push(es)
}
const limit=2*size, cuts=seq(limit), masks=seq(4)
const points=seq(limit+1).flatMap(a => seq(limit+1).map(b => [a,b]))
const data=bySize.flat().map(e => ({
  e, forms:masks.map(m=>affine(e,m)), table:points.map(([a,b])=>value(e,a,b))
}))
const reps=new Map()
const tally={levels:data.length, rows:0, cutTests:0, gaps:0, masked:0, dormant:0,
  profiles:0, pairs:0, ladders:0, deletions:0}
for (const u of data) for (const v of data) {
  tally.rows++
  const ub=u.e.d+v.e.d+2
  const crossed=cuts.map(()=>false)
  let gap=false, seen=false
  for (const [p,[a,b]] of points.entries()) {
    const i=u.table[p], j=v.table[p]
    if (j>i+v.e.d && Math.max(a,b)<=ub) gap=true
    if (j>i+v.e.d) seen=true
    for (let t=Math.max(i,a-1,b-1);t<j && t<limit;t++) crossed[t]=true
  }
  assert.equal(seen,gap)
  const free=masks.filter(m => unbounded(u.forms[m],v.forms[m]))
  assert.equal(gap,free.length>0)
  if (gap) tally.gaps++
  if (gap && !free.includes(3)) tally.masked++
  if (gap && !crossed[0]) tally.dormant++
  for (const b of cuts) {
    const hit=masks.some(m => attainable(u.forms[m],v.forms[m],b))
    assert.equal(crossed[b],hit)
    if (hit && b>=v.e.d) assert.ok(crossed.slice(b).every(Boolean))
    tally.cutTests++
  }
  const key=crossed.map(Number).join('')+Number(gap)
  if (!reps.has(key)) reps.set(key,{u,v,gap,crossed})
}
tally.profiles=reps.size

// Direct closure over sampled valuations, including a separate test for
// unbounded output on a reachable input pattern. Revisit rows to a fixed point.
function run(rs) {
  let k=0
  for (;;) {
    const before=k
    for (const {u,v} of rs) for (const p of points.keys())
      if (u.table[p]<=k) k=Math.max(k,Math.min(limit,v.table[p]))
    if (k===before) break
  }
  const free=rs.some(({u,v})=>masks.some(m=>unbounded(u.forms[m],v.forms[m]) &&
    value(u.e,m&1,(m>>1)&1)<=k))
  return [k,free]
}
for (const a of reps.values()) for (const b of reps.values()) {
  const stop=cuts.find(i=>!a.crossed[i]&&!b.crossed[i]) ?? limit
  assert.deepEqual(run([a,b]),[stop,stop===limit && (a.gap||b.gap)])
  tally.pairs++
}

// Controls for naive tests. A guard at zero can hide escape from an
// all-positive sample. A freely growing output can remain unreachable.
const row=(u,v)=>({u,v})
function observe(rs) {
  const cap=2+Math.max(0,...rs.flatMap(({u,v})=>[u.d,v.d]))
  const hits=seq(cap).map(b=>rs.some(({u,v})=>masks.some(m=>
    attainable(affine(u,m),affine(v,m),b))))
  const gap=rs.some(({u,v})=>masks.some(m=>unbounded(affine(u,m),affine(v,m))))
  return [hits.indexOf(false),hits.every(Boolean) && gap]
}
assert.deepEqual(observe([row(imax(x,y),x)]),[-1,true])
assert.deepEqual(observe([row(max(x,y),x)]),[0,false])
assert.deepEqual(observe([row(number(2),x)]),[0,false])
assert.deepEqual(observe([row(x,succ(x))]),[-1,false])
assert.deepEqual(observe([row(max(x,number(8)),succ(x)),row(zero,number(8))]),[-1,false])
for (let h=1;h<=24;h++) {
  const rs=seq(h).map(i=>row(number(i),number(i+1)))
  rs.push(row(max(x,number(h)),succ(x)),row(number(h+1),x))
  assert.deepEqual(observe(rs),[-1,true])
  for (let i=0;i<rs.length;i++) {
    const less=rs.filter((_,j)=>i!==j)
    assert.deepEqual(observe(less),[i>h?-1:i,false])
    tally.deletions++
  }
  tally.ladders++
}
if (process.argv.includes('--check')) {
  assert.deepEqual(tally, {
    levels:411, rows:168921, cutTests:1689210, gaps:84922, masked:10962,
    dormant:35230, profiles:26, pairs:676, ladders:24, deletions:348
  })
  console.log('Shared-rank checks passed on 168921 rows, 676 profile pairs and 348 deletions.')
} else {
  console.log(tally)
}
