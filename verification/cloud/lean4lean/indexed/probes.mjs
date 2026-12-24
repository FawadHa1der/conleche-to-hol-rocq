// Independent, bounded experiment for CutViewContext. No Rocq imports.
// The observer runs forward from rank 0 over concrete transfers, with
// Infinity as a formal unbounded parameter. This is a finite surrogate
// for the fixed generic-sort typing query, not a LeanPort type checker.
import assert from 'node:assert/strict'

const seq = n => Array.from({length:n}, (_,i) => i)
const tail = 8, top = 12, cap = 21
// Cut 8 can be missing while all cuts above it cross, so retain slack.
const cuts = seq(top), ranks = seq(top+1)
const full = (1 << top) - 1
const values = [...seq(cap+1), Infinity]
const num = n => ({eval:() => n, depth:n})
const x = {eval:a => a, depth:0}, y = {eval:(_,b) => b, depth:0}
const succ = u => ({eval:(a,b) => 1+u.eval(a,b), depth:1+u.depth})
const binary = f => (u,v) => ({
  eval:(a,b) => f(u.eval(a,b),v.eval(a,b)), depth:Math.max(u.depth,v.depth)
})
const max = binary(Math.max)
const imax = binary((i,j) => j === 0 ? 0 : Math.max(i,j))

// Record the greatest output available at each input, then include all
// lower inputs by downward closure. Keep numerical outputs distinct from
// Infinity, even if they exceed the last represented rank.
function row(u,v,arity=1) {
  const next = [...ranks]
  let gap = false
  for (const a of values) for (const b of arity === 2 ? values : [0]) {
    const i = u.eval(a,b), j = v.eval(a,b)
    if (a <= cap && b <= cap && i + v.depth < j) gap = true
    if (i <= top) next[i] = Math.max(next[i], j === Infinity ? j : Math.min(top,j))
  }
  for (let k=1;k<=top;k++) next[k] = Math.max(next[k],next[k-1])
  assert.equal(next[top] === Infinity,gap)
  return next
}
const empty = ranks
const join = (a,b) => ranks.map(i => Math.max(a[i],b[i]))
const mask = a => cuts.reduce((m,i) => a[i] > i ? m | (1 << i) : m,0)
function observe(a,b) {
  let i = 0
  for (;;) {
    const j = Math.max(a[i],b[i])
    if (j === i) return false
    if (j === Infinity) return true
    i = j
  }
}
const firstMiss = m => cuts.find(i => !(m & (1 << i))) ?? top

// All 256 arbitrary prefixes followed by each of three tails. Realize
// them using actual rows so the observer never reads a predicted profile.
const steps = seq(tail).map(i => row(num(i),num(i+1)))
// For each base, compress every consecutive prefix run i,...,j-1 into
// the one jump i → j to check invariance under changing the actual steps.
function compress(prefix,suffix) {
  let block = suffix
  for (let i=0;i<tail;) {
    if (!(prefix & (1 << i))) { i++; continue }
    let j = i+1
    while (prefix & (1 << j)) j++
    block = join(block,row(num(i),num(j)))
    i = j
  }
  return block
}
const histories = []
for (const [kind,suffix] of [
  ['stop',empty], ['climb',row(max(x,num(tail)),succ(x))], ['escape',row(num(tail),x)]
]) {
  for (const prefix of seq(1 << tail)) {
    let block = suffix
    for (const i of seq(tail)) if (prefix & (1 << i)) block = join(block,steps[i])
    const bits = prefix | (kind === 'stop' ? 0 : full - ((1 << tail)-1))
    assert.equal(mask(block),bits)
    histories.push({block,bits,escape:kind === 'escape',variant:compress(prefix,suffix)})
  }
}

// All level trees up to height h, counting every internal node on a path.
// Count structural pairs before deduplicating equal transfer tables.
function levels(h,arity) {
  const out = arity === 2 ? [num(0),x,y] : [num(0),x]
  if (!h) return out
  const prev = levels(h-1,arity)
  for (const u of prev) {
    out.push(succ(u))
    for (const v of prev) out.push(max(u,v),imax(u,v))
  }
  return out
}
// An escaping unary transfer should cross a suffix with no holes.
const terms = levels(2,1)
const unary = new Map()
const keep = (set,t) => set.set(t.join(','),t)
keep(unary,empty)
for (const u of terms) for (const v of terms) keep(unary,row(u,v))

const climb = row(x,succ(x))
const oneBinary = [empty,climb]
const twoUnary = [empty,climb]
for (const {block,escape} of histories) assert.equal(observe(block,climb),escape)
for (const b of seq(tail+1)) {
  const c = row(x,num(b)), d = row(num(b+1),x)
  const pair = join(c,d)
  const single = row(imax(num(b+1),y),max(num(b),imax(x,y)),2)
  const guarded = row(imax(num(b+1),x),max(num(b),imax(succ(x),x)))
  const suffix = row(num(b),x)
  for (const addition of [c,d,guarded,suffix]) keep(unary,addition)
  oneBinary.push(single)
  twoUnary.push(pair)
  for (const t of [pair,single,guarded]) assert.equal(mask(t),full ^ (1 << b))
  for (const {block,bits,escape} of histories) {
    const hit = !!(bits & (1 << b))
    assert.equal(observe(block,pair),hit)
    assert.equal(observe(block,single),hit)
    assert.equal(observe(block,guarded),escape && hit)
    assert.equal(observe(block,suffix),firstMiss(bits) >= b)
  }
}

for (const t of unary.values()) if (t[top] === Infinity) {
  const start = t.indexOf(Infinity)
  for (const i of cuts) assert.equal(t[i] > i, i >= start)
}

// Also include all binary rows over levels of height at most one.
const twoVars = levels(1,2)
for (const u of twoVars) for (const v of twoVars) oneBinary.push(row(u,v,2))

// Test every combination of up to two sampled unary rows as well.
const pairs = new Map()
for (const t of unary.values()) for (const u of unary.values()) keep(pairs,join(t,u))
const answers = (base,additions) =>
  Array.from(additions,t => observe(base,t) ? '1' : '0').join('')
for (const h of histories) {
  h.one = answers(h.block,unary.values())
  h.two = answers(h.block,pairs.values())
  h.direct = answers(h.block,oneBinary)
  h.split = answers(h.block,twoUnary)
  assert.equal(h.one,answers(h.variant,unary.values()))
  assert.equal(h.two,answers(h.variant,pairs.values()))
  assert.equal(h.direct,answers(h.variant,oneBinary))
  assert.equal(h.split,answers(h.variant,twoUnary))
}
const tally = {levels:terms.length,rows:terms.length**2,unaryTables:unary.size,
  pairTables:pairs.size,binaryRows:twoVars.length**2,histories:histories.length,
  changed:histories.filter(h => h.block.join() !== h.variant.join()).length,
  unaryClasses:new Set(histories.map(h => h.one)).size,
  binaryClasses:new Set(histories.map(h => h.direct)).size,
  comparisons:0,needTwoUnary:0}
for (const [i,h] of histories.entries()) for (const k of histories.slice(i)) {
  const same = h.escape === k.escape && h.bits === k.bits
  const coarse = h.escape === k.escape && (h.escape ? h.bits === k.bits :
    firstMiss(h.bits) === firstMiss(k.bits))
  assert.equal(h.one === k.one,coarse)
  assert.equal(h.two === k.two,same)
  assert.equal(h.direct === k.direct,same)
  assert.equal(h.split === k.split,same)
  tally.comparisons++
  if (coarse && !same) tally.needTwoUnary++
}

// Negative controls. Identifying the two parameters loses the escape.
// Dropping the output guard instead accidentally crosses even cut 0.
const idle = row(num(1),num(1)), step = row(num(1),num(2))
assert.equal(answers(idle,unary.values()),answers(step,unary.values()))
assert.notEqual(answers(idle,oneBinary),answers(step,oneBinary))
const onlyZero = row(num(0),num(1))
assert.equal(observe(onlyZero,oneBinary[2]),true)
assert.equal(observe(onlyZero,row(imax(num(1),x),imax(x,x))),false)
assert.equal(observe(empty,oneBinary[2]),false)
assert.equal(observe(empty,row(imax(num(1),y),x,2)),true)

// A unary successor without the second imax also crosses 0 at x=0.
// An escaping base missing just that cut now spuriously succeeds.
const missesZero = row(num(1),x)
assert.equal(observe(missesZero,row(imax(num(1),x),succ(x))),true)
assert.equal(observe(missesZero,row(imax(num(1),x),imax(succ(x),x))),false)

if (process.argv.includes('--check')) {
  assert.deepEqual(tally,{levels:302,rows:91204,unaryTables:33,pairTables:193,
    binaryRows:576,histories:768,changed:603,unaryClasses:266,binaryClasses:768,
    comparisons:295296,needTwoUnary:43435})
  console.log('Probe checks passed for 768 profiles and 295296 unordered pairs including self-pairs.')
} else {
  console.log(JSON.stringify(tally,null,2))
}
