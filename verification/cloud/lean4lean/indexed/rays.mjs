// Independent finite experiments for crossing, escape and equivalence.
// One side evaluates syntax on a whole grid. The other observes only
// the zero pattern's base and the rays through its positive coordinates.
import assert from 'node:assert/strict'

const seq = n => Array.from({length:n}, (_,i) => i)
const zero = {depth:0, eval:() => 0}
const param = i => ({depth:0, eval:xs => xs[i]})
const succ = e => ({depth:e.depth+1, eval:xs => 1+e.eval(xs)})
const max = (u,v) => ({
  depth:Math.max(u.depth,v.depth),
  eval:xs => Math.max(u.eval(xs),v.eval(xs))
})
const imax = (u,v) => ({
  depth:Math.max(u.depth,v.depth),
  eval:xs => {
    const guard = v.eval(xs)
    return guard === 0 ? 0 : Math.max(u.eval(xs),guard)
  }
})

// Exhaustive syntax by node count. Include unused parameters and all
// ordered, repeated arguments, even when they yield the same function.
function terms(arity,size) {
  const bucket = [[],[zero,...seq(arity).map(param)]]
  for (let n=2;n<=size;n++) {
    const row = bucket[n-1].map(succ)
    for (let k=1;k<n-1;k++) for (const a of bucket[k]) for (const b of bucket[n-k-1]) {
      row.push(max(a,b),imax(a,b))
    }
    bucket.push(row)
  }
  return bucket.flat()
}

function samples(e, base, height) {
  const result = [e.eval(base)]
  for (const i of base.keys()) if (base[i] === 1) {
    const spike = base.slice()
    spike[i] = height
    result.push(e.eval(spike))
  }
  return result
}

function observe(u,v,h) {
  let equal = u[0] === v[0], grows = false, escape = false
  for (let i=1;i<u.length;i++) {
    if (v[i] >= h && u[i] < v[i]) grows = true
    if (u[i] < h && h <= v[i]) escape = true
    if (u[i] !== v[i]) equal = false
  }
  return {equal, escape, crosses:k => u[0] <= k && (v[0] > k || grows)}
}

function grid(base,cap) {
  let rows = [[]]
  for (const positive of base) {
    const allowed = positive ? seq(cap).map(i => i+1) : [0]
    rows = rows.flatMap(xs => allowed.map(x => [...xs,x]))
  }
  return rows
}

// Bit k records a crossing of k. Cap is at least d(u)+d(v)+2 for
// escape and at least k+1 for every cut tested. Equality here means
// exact agreement at every point of this finite grid.
function brute(u,v,depth,cap) {
  let equal = true, escape = false, hits = 0
  for (let i=0;i<u.length;i++) {
    const a = u[i], b = v[i]
    if (a !== b) equal = false
    if (a+depth < b) escape = true
    if (a < b && a < cap) hits |= (1 << Math.min(b,cap)) - (1 << a)
  }
  return {equal,escape,hits}
}

function bits(probe,cap) {
  let hits = 0
  for (let k=0;k<cap;k++) if (probe.crosses(k)) hits |= 1 << k
  return hits
}

const stats = {levels:0, rows:0, patterns:0, points:0, cuts:0, equivalent:0, escaping:0,
  lowCross:0, lowEscape:0, lowEqual:0, sharp:0}
function check(arity,size,extra=[]) {
  const levels = terms(arity,size).concat(extra)
  const cap = 2+2*Math.max(...levels.map(e=>e.depth))
  assert.ok(cap < 31)
  const masks = seq(2**arity).map(mask => seq(arity).map(i => (mask>>i)&1))
  const cases = masks.map(base => {
    const points = grid(base,cap)
    return levels.map(e => ({
      table:Uint16Array.from(points, e.eval),
      rays:seq(cap+1).map(h => samples(e,base,h))
    }))
  })
  stats.levels += levels.length
  for (const i of levels.keys()) for (const j of levels.keys()) {
    stats.rows++
    const depth = levels[j].depth
    const h = 2+Math.max(levels[i].depth,depth)
    let escaping = false, equal = true, hits = 0
    let lowEscape = false, lowEqual = true, lowHits = 0
    for (const records of cases) {
      const u = records[i], v = records[j]
      const expected = brute(u.table,v.table,depth,cap)
      const test = observe(u.rays[h],v.rays[h],h)
      // Assert even the per-pattern answers before taking unions.
      assert.equal(test.escape,expected.escape)
      assert.equal(test.equal,expected.equal)
      assert.equal(bits(test,cap),expected.hits)
      escaping ||= expected.escape
      equal &&= expected.equal
      hits |= expected.hits
      stats.patterns++
      stats.points += u.table.length
      stats.cuts += cap
      const low = observe(u.rays[h-1],v.rays[h-1],h-1)
      lowEscape ||= low.escape
      lowEqual &&= low.equal
      lowHits |= bits(low,cap)
    }
    if (escaping) stats.escaping++
    if (equal) stats.equivalent++
    if (lowEscape !== escaping) stats.lowEscape++
    if (lowEqual !== equal) stats.lowEqual++
    if (lowHits !== hits) stats.lowCross++
  }
}

const [x,y,z,w] = seq(4).map(param)
check(0,7)
check(1,6)
check(2,5)
check(3,4)
check(4,3,[imax(imax(x,y),imax(z,w)), imax(max(y,z),imax(x,w)),
  imax(succ(y),imax(x,max(z,w))), max(imax(x,y),imax(z,w))])

// A drop of one in spike height can mask all three differences.
// u = y+d, v = max(imax x y, y+d). At y=0 the guard hides x.
// At y>=1 the low spike d+1 cannot overtake the baseline.
const patterns = [[0,0],[0,1],[1,0],[1,1]]
function probe(u,v,h) {
  const rows = patterns.map(b => observe(samples(u,b,h),samples(v,b,h),h))
  return {equal:rows.every(r=>r.equal), escape:rows.some(r=>r.escape),
    crosses:k => rows.some(r=>r.crosses(k))}
}
let u = y
for (let d=0;d<=64;d++) {
  const v = max(imax(x,y),u)
  const normal = probe(u,v,d+2), low = probe(u,v,d+1)
  assert.ok(!normal.equal && normal.escape)
  assert.ok(low.equal && !low.escape)
  for (const k of [d,d+1,d+2,1000000]) {
    assert.equal(normal.crosses(k),k>d)
    assert.ok(!low.crosses(k))
    if (k>d) {
      const xs = [k+1,1]
      assert.ok(u.eval(xs)<=k && k<v.eval(xs))
    }
  }
  const witness = [2*d+2,1]
  assert.ok(u.eval(witness)+v.depth < v.eval(witness))
  stats.sharp++
  u = succ(u)
}

// A low spike can also spuriously announce escape. With x fixed at
// one, pushing y to two gives 1 < 2 <= 2 although v = u+1 everywhere.
assert.ok(probe(x,succ(x),2).escape)
assert.ok(!probe(x,succ(x),3).escape)
if (process.argv.includes('--check')) {
  assert.deepEqual(stats, {
    levels:1465, rows:584779, patterns:1617245, points:51087139,
    cuts:17097414, equivalent:78355, escaping:165331,
    lowCross:4525, lowEscape:12578, lowEqual:4952, sharp:65
  })
  console.log('Ray and grid answers agreed on 584779 rows and 17097414 per-pattern cut tests. ' +
    'One lower spike missed all three distinctions at 65 depths.')
} else {
  console.log(stats)
}
