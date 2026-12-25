// Experimental obstruction to a 13-query two-round observer for
// h=1, k=2, D>=6. Run with node hard-sides.mjs. Not a kernel proof.
// Coordinates are marker M, outside Y and Z, signal T.
//
// Fourteen yes/no pairs share a negative reference for comparing the
// first replies. Count a pair as lost as soon as *either* member gives
// a different reply from that reference. Repeat with Y and Z exchanged.
// Each first probe allowed by PhasePrice.forced loses at most two pairs
// summed over both orientations. Hence after n first probes at least
// one orientation still has >=14-n pairs sharing its first answers.
// Every second probe can separate only one of those pairs. The entire
// second list is fixed by the common first answers, so it needs >=14-n
// probes. This argument does not require a particular reply decoder.
import assert from 'node:assert/strict'

const names = 'MYZT'
const param = i => ({kind:'var', i:names.indexOf(i)})
const add = (x,n) => ({kind:'add', x, n})
const num = n => add({kind:'zero'}, n)
const max = (x,y) => ({kind:'max', x, y})
const imax = (x,y) => ({kind:'imax', x, y})
const join = xs => xs.reduce(max, num(0))

// Compile actual level syntax, keeping the successor bound separate.
function compile(t) {
  if (t.kind === 'zero') return {depth:0, at:()=>0}
  if (t.kind === 'var') {
    assert.ok(t.i >= 0 && t.i < 4)
    return {depth:0, at:v=>v[t.i]}
  }
  const a = compile(t.x)
  if (t.kind === 'add')
    return {depth:a.depth+t.n, at:v=>a.at(v)+t.n}
  const b = compile(t.y)
  const depth = Math.max(a.depth,b.depth)
  return {depth, at:v=>{
    const right = b.at(v)
    return !right && t.kind === 'imax' ? 0 : Math.max(a.at(v),right)
  }}
}

// A term on support S charges every coordinate there at offset |S|+1.
// Drop one winner by 1 to let exactly that coordinate attain the high
// cut. The Y-only face hides T regardless of magnitude. More precisely,
// gate each charge by its support, with M or Z as the outer guard so
// partial gates cannot leak T onto the Y-only face.
function level({winner, markerFloor=5, zFloor=6, tzFloor=6, raised=false, freeM=false}={}) {
  const terms = [num(+raised), imax(add(param('Y'),6),param('Y')),
    freeM ? num(0) : imax(param('T'),param('M'))]
  for (const support of ['M','Z','TZ','ZM','TZM']) {
    const row = [...support].map(i => {
      const offset = support.length+1
      return add(param(i), offset - Number(winner===support+'/'+i))
    })
    if (support === 'M') row.push(num(markerFloor))
    if (support === 'Z') row.push(num(zFloor))
    if (support === 'TZ') row.push(num(tzFloor))
    terms.push([...support].reduce((t,i)=>imax(t,param(i)),join(row)))
  }
  // On strict extensions involving Y all differences disappear.
  for (const i of ['M','Z']) {
    const tall = add(join(['Y','T',i].map(param)),6)
    terms.push(imax(imax(tall,param('Y')),param(i)))
  }
  const u = compile(join(terms))
  assert.equal(u.depth,6)
  return u.at
}

// Public output from WindowWorld.out. A crossing at cut a requires
// hidden <= a < public. For every constructed level and every t>=0,
// input [0,1,0,t] has hidden value 7 by the outer guards and public
// value >=t. This handles ALL cuts >=7. Search the other seven below.
function out([m,y,z,t]) {
  const weight = +(m>0) + +(y>0) + +(z>0) + +(t>0)
  return Math.max(5, m ? Math.max(m+2,6,t) : 0,
    y||z ? Math.max(m,y,z,t)+weight+1 : 0)
}
function* grid(H) {
  for (let m=0;m<=H;m++) for (let y=0;y<=H;y++)
    for (let z=0;z<=H;z++) for (let t=0;t<=H;t++) yield [m,y,z,t]
}

// A common expensive Y, blocked M and blocked Z. The eight winners
// below leave the three initial delayed rays unchanged. The 'zero',
// 'marker price', 'Z low' and 'TZ low' pairs give twelve obligations
// in total on that branch. 'TZ/T' and 'release M' give two more
// obligations when the first probes have missed them.
const pairs = []
for (const winner of ['M/M','Z/Z','TZ/Z','ZM/Z','ZM/M','TZM/T','TZM/Z','TZM/M'])
  pairs.push([winner, level({winner}), level()])
const hit = {winner:'ZM/M'}
pairs.push(['zero',level(hit),level({...hit,raised:true})])
pairs.push(['marker price',level(hit),
  level({...hit,markerFloor:6})])
const zWin = {winner:'Z/Z', markerFloor:6}
pairs.push(['Z low',level({...zWin,zFloor:5}),level(zWin)])
pairs.push(['TZ/T',level({winner:'TZ/T'}),level()])
pairs.push(['release M',level({freeM:true}),level()])
const low={winner:'TZ/Z',zFloor:0,markerFloor:6}
pairs.push(['TZ low',level({...low,tzFloor:5}),level(low)])
assert.equal(pairs.length,14)
const tests=pairs.flatMap(([,yes,no])=>[yes,no])
const base=level()
const rays=q=>[[1,0,0,q],[0,1,0,q],[0,0,1,q]]
for (const u of [...tests.slice(0,22),...tests.slice(-2)])
  for (const q of [8,9,16,64]) assert.deepEqual(rays(q).map(u),[q,7,q+3])
for (const u of tests)
  for (const t of [0,1,7,8,1000]) assert.equal(u([0,1,0,t]),7)

// Finite reduction for this experiment. Every intermediate value
// equals a coordinate (possibly the extra coordinate 0) plus an
// offset in 0..6. All comparisons, including imax zero guards, depend
// only on the order of these shifted coordinates. Sorting with zero
// and shrinking each successive gap larger than 7 to exactly 7 keeps
// that order, including ties. Four coordinates then fit in 0..28.
// Include the whole height-8 grid independently as a regression.
const reach=tests.map(()=>Array(7).fill(false))
const examples=pairs.map(()=>null)
const losses=new Map()
const swap=([m,y,z,t])=>[m,z,y,t]
const key=([m,y,z,t])=>((m*29+y)*29+z)*29+t
let rows=0, bounded=0
for (const v of grid(28)) {
  const height=Math.max(...v)
  if (height<=8) bounded++
  else {
    const sorted=[0,...v].sort((a,b)=>a-b)
    if (sorted.some((x,i)=>i && x-sorted[i-1]>7)) continue
  }
  rows++
  const answer=tests.map(f=>f(v))
  const target=out(v), expected=base(v)
  let lost=0, split=-1
  for (let i=0;i<answer.length;i++)
    for (let a=answer[i];a<7 && a<target;a++) reach[i][a]=true
  for (let i=0;i<pairs.length;i++) {
    const yes=answer[2*i], no=answer[2*i+1]
    if (yes!==expected || no!==expected) lost|=1<<i
    if (yes===no) continue
    if (split>=0) assert.fail(JSON.stringify({v,split,i}))
    split=i
    examples[i] ??= v
  }
  const [m,y,z,t]=v
  // At budget 13, PhasePrice.forced excludes full marker rows
  // with t<=wall. An active exterior gives wall>=t. With just M
  // active among M,Y,Z we have wall>=max(6,m+2).
  if (m && (y || z || t<=Math.max(6,m+2))) continue
  losses.set(key(v), {v,lost})
}
assert.equal(bounded,9**4)
for (let i=0;i<pairs.length;i++) {
  const tag=pairs[i][0]
  assert.ok(reach[2*i].every(Boolean),tag+' missing positive crossing')
  assert.ok(!reach[2*i+1].every(Boolean),tag+' negative has every crossing')
  assert.ok(examples[i],tag+' has no separating query')
  console.log(tag,'separator',examples[i].join(','),
    'first missed cut',reach[2*i+1].indexOf(false))
}
const pop=n=>n ? 1+pop(n&(n-1)) : 0
const profiles=new Set()
let maxLost=0
for (const {v,lost} of losses.values()) {
  const other=losses.get(key(swap(v))).lost
  const count=pop(lost)+pop(other)
  if (count>2) assert.fail(JSON.stringify({v,lost,other}))
  maxLost=Math.max(maxLost,count)
  profiles.add(lost|(other<<pairs.length))
}
const rayLoss=rays(8).reduce((mask,v)=>mask|losses.get(key(v)).lost,0)
assert.equal(pairs.length-pop(rayLoss),12)
console.log({bounded,rows,profiles:profiles.size,maxLost,
  pairsPerOrientation:pairs.length,afterThreeRays:pairs.length-pop(rayLoss)})
