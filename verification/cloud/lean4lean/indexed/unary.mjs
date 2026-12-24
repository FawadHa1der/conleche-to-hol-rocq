// Independent finite probes of the depth-free recognition algorithms.
import assert from 'node:assert/strict'

const range = n => Array.from({length:n}, (_, i) => i)
const num = c => () => c
const param = i => x => x[i]
const add = (f, n) => x => f(x) + n
const max = (f, g) => x => Math.max(f(x), g(x))
const imax = (f, g) => x => {
  const r = g(x)
  return r === 0 ? 0 : Math.max(f(x), r)
}

// Reconstruct an envelope by probing every nonzero support, independently
// of the two board tests. The grid height is chosen from the generator.
function reference(u, h, f) {
  const c = f(range(u).fill(0))
  const shifts = range(u).map(i => f(range(u).map(j => i === j ? h : 0)) - h)
  if (shifts.some(t => t > c)) return false
  const env = x => Math.max(c, ...x.map((v, i) => shifts[i] < 0 ? 0 : v + shifts[i]))
  // In a fixed support, record the minimum and all large-coordinate slopes.
  // Inactive coordinates have value zero throughout that support.
  for (let m = 0; m < (1 << u); m++) {
    const xs = range(u).map(i => (m >> i) & 1)
    if (env(xs) !== f(xs)) return false
    for (const i of range(u)) if (xs[i]) {
      xs[i] = h
      if (env(xs) !== f(xs)) return false
      xs[i] = 1
    }
  }
  return true
}

// Only this procedure has no access to the generator's depth parameter.
function decide(u, f) {
  const trace = []
  const ask = xs => {
    const y = f(xs)
    trace.push(xs)
    return y
  }
  let answer = true
  if (u === 1) {
    const c = ask([0]), a = ask([1]), b = ask([c ? 2 : 0])
    answer = c === 0 ? a <= 1 : a <= c || a === c + 1 && b > a
  } else if (u >= 2) {
    const c = ask(range(u).fill(0))
    const axis = range(u).map(i => ask(range(u).map(j => i === j ? c + 2 : 0)))
    const board = b => axis.map(z => z < c + 2 ? b + 1 : b - Math.min(c, z - c - 2))
    const p = ask(board(c)), q = ask(board(c + 1))
    answer = p <= c && q <= c + 1
  }
  return {answer, trace}
}

let trials = 0, accepted = 0, overestimates = 0
function check(u, h, f) {
  const {answer, trace} = decide(u, f)
  const c = f(range(u).fill(0))
  const height = u === 1 ? (c ? 2 : 1) : c + 2
  assert.equal(trace.length, u === 0 ? 0 : u === 1 ? 3 : u + 3)
  assert.ok(trace.flat().every(x => x <= height))
  assert.equal(answer, reference(u, h, f))
  if (u >= 2) {
    for (const axis of trace.slice(1, u + 1)) {
      const near = Math.min(c, f(axis) - height)
      const far = Math.min(c, f(axis.map(x => x ? h : 0)) - h)
      if (near >= 0 && near > far) {
        assert.ok(!answer && f(trace.at(-1)) > c + 1)
        overestimates++
      }
    }
  }
  trials++
  if (answer) accepted++
}

const x = param(0)
for (let c = 0; c <= 24; c++) {
  check(1, 26, num(c))
  for (let a = c; a <= 24; a++) for (let b = 0; b <= 24; b++) {
    check(1, 26, max(num(c), imax(max(num(a), add(x, b)), x)))
  }
}
const unary = trials

// A naive assumption that the short probes always recover slopes fails.
check(2, 7, max(num(1), imax(num(5), x)))
assert.equal(overestimates, 1)

// At origin c, a pair that agrees at every height below c+2.
for (const c of range(32)) {
  const y = param(1)
  const yes = add(y, c), no = max(yes, imax(x, y))
  for (const a of range(c + 2)) for (const b of range(c + 2)) {
    assert.equal(yes([a,b]), no([a,b]))
  }
  assert.notEqual(yes([c+2,1]), no([c+2,1]))
  check(2, c + 2, yes)
  check(2, c + 2, no)
}

let seed = 1104
const pick = n => {
  seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0
  return Math.floor(seed / (2 ** 32) * n)
}
for (const u of [0,2,3,4]) {
  function sample(d) {
    if (d === 0) return u && pick(4) ? param(pick(u)) : num(pick(20))
    const f = sample(d - 1)
    const branch = pick(4)
    if (branch === 0) return add(f, pick(20))
    return (branch === 1 ? max : imax)(f, sample(d - 1))
  }
  // At most seven shifts, each at most 19.
  for (let i = 0; i < 512; i++) check(u, 135, sample(6))
}

const stats = {unary, trials, accepted, overestimates}
if (process.argv.includes("--check")) {
  assert.deepEqual(stats, {unary:8150, trials:10263, accepted:1510, overestimates:34})
  console.log("Depth-free checks passed for 10,263 levels including 8,150 unary inputs. Found 34 spurious axis offsets.")
} else console.log(stats)
