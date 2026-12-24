// A finite observation of two extra universe variables. No imports
// from the proof tree and no extrapolation from reaching the cap.
import assert from 'node:assert/strict'

const nodes = 7, cap = 12
const ns = Array.from({length: cap + 1}, (_,i) => i)
const extra = [0, 1, 2, 4, 12, 24, 25]
const point = ns.flatMap(x => extra.flatMap(y => extra.map(z => [0,x,y,z])))
const index = (x,y,z) => (x * extra.length + extra.indexOf(y)) * extra.length + extra.indexOf(z)
const dp = Array.from({length:nodes+1}, () => new Map())
const insert = (n,t) => dp[n].set(t.join(','),t)
for (let i=0; i<4; i++) insert(1, point.map(p => p[i]))
for (let n=2; n<=nodes; n++) {
  for (const t of dp[n-1].values()) insert(n,t.map(x => x+1))
  for (let j=1; j<n-1; j++) for (const p of dp[j].values()) {
    for (const q of dp[n-1-j].values()) {
      const a = p.map((x,i) => Math.max(x,q[i]))
      insert(n,a)
      insert(n,a.map((x,i) => q[i] === 0 ? 0 : x))
    }
  }
}

const tables = [...new Map(dp.flatMap(d => [...d])).values()]
const data = tables.map(t => {
  const get = (x,y,z) => t[index(x,y,z)]
  const sample = ns.map(x => get(x,1,1))
  const varies = point.some(([,x,y,z],j) => t[j] !== sample[x])
  const probe = get(1,24,24) !== get(1,25,25)
  assert.equal(varies,probe)
  const max = ns.map(x => Math.max(...extra.flatMap(y => extra.map(z => get(x,y,z)))))
  const growth = ns.map(x => get(x,24,24) !== get(x,25,25))
  return {sample,max,growth,free:probe}
})

// Direct downward closure over the sampled valuations. The second
// component records growth on a large diagonal at a reachable input.
function observe(rs) {
  let high=0, visible=false
  for (let j=0; j<=high; j++) for (const r of rs) {
    if (r.growth[j]) visible=true
    high=Math.min(cap,Math.max(high,r.max[j]))
  }
  return high + (visible ? cap+1 : 0)
}

function profile(rs) {
  const start=rs.some(r => r.sample[0]>0)
  const floor=rs.some(r => r.free) ? -1 :
    ns.find(j => j>0 && rs.every(r => r.sample[j]<=j)) ?? cap+1
  return Number(start) + ':' + floor
}

const seed = {sample:ns.map(()=>1), max:ns.map(()=>1), growth:ns.map(()=>false), free:false}
const profiles = new Map(), answers = new Map()
function record(rs) {
  const base=observe(rs), pos=observe([seed,...rs])
  const key=profile(rs)
  const obs=Number(base>0) + ':' + pos
  if (profiles.has(key)) assert.equal(profiles.get(key),obs)
  if (answers.has(obs)) assert.equal(answers.get(obs),key)
  profiles.set(key,obs)
  answers.set(obs,key)
  return base
}
const singles = data.map(a => record([a]))
const seeded = data.map(a => observe([a,seed]))
let pairs=0, separated=0, newGrowth=0, bothDormant=0
for (let i=0; i<data.length; i++) for (let j=i; j<data.length; j++) {
  pairs++
  const joint=record([data[i],data[j]])
  if (singles[i]===singles[j] && seeded[i]!==seeded[j]) separated++
  if (joint>cap && singles[i]<=cap && singles[j]<=cap) newGrowth++
  if (singles[i]===0 && singles[j]===0) {
    bothDormant++
    assert.equal(joint,0)
  }
}

// Exhaust triples of distinct representatives of observed profiles.
// Equality of a triple's observed outcomes with a pair is tested
// using closure and the seed, independently of the predicted floor.
const reps = [...new Map(data.map(x => [profile([x]),x])).values()]
const signature = rs => observe(rs)+':'+observe([...rs,seed])
let triples=0, needTwo=0
for (let i=0; i<reps.length; i++) for (let j=i+1; j<reps.length; j++) {
  for (let k=j+1; k<reps.length; k++) {
    triples++
    const a=reps[i], b=reps[j], c=reps[k], t=signature([a,b,c])
    assert.ok([[a,b],[a,c],[b,c]].some(rs => signature(rs)===t))
    if (![a,b,c].some(x => signature([x])===t)) needTwo++
  }
}
const totals={tables:tables.length,free:data.filter(x=>x.free).length,
  dormantFree:data.filter((x,i)=>x.free&&singles[i]===0).length,
  singles:reps.length,profiles:profiles.size,pairs,separated,
  newGrowth,bothDormant,triples,needTwo}
if (process.argv.includes('--check')) {
  assert.deepEqual(totals,{
    tables:757,free:717,dormantFree:61,singles:14,profiles:14,pairs:286903,
    separated:578,newGrowth:1891,bothDormant:2485,triples:364,needTwo:113
  })
  console.log('Two-extra-variable checks passed on 757 tables, 286903 pairs and 364 representative triples.')
} else {
  console.log(totals)
}
