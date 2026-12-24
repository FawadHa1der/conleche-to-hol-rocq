// Independent execution of the bounded alpha traversal on identical
// closed products. No Rocq artifacts or precomputed profiles are read.
import assert from 'node:assert/strict'

const leaf = null
const fork = (a, b) => [a, b]
const extend = (n, t = leaf) => n ? fork(extend(n - 1, t), leaf) : t
const right = n => n ? fork(leaf, right(n - 1)) : leaf
const full = n => n ? fork(full(n - 1), full(n - 1)) : leaf
const opposite = fork(full(4), extend(10))
const high = n => extend(26+n, full(5))
const low = n => fork(fork(extend(29+n), opposite), leaf)
const nine = fork(full(3), fork(leaf, leaf))
const twenty = fork(full(4), fork(full(2), leaf))
const bottom = m => m ? fork(extend(4+m), twenty) : fork(full(4), nine)
const sample = (h, i) => extend(h-25+i, bottom(20-i))

// The tag is an application to a selector with three nested lambdas.
// A level, constant name or variable index resides at its own node.
const tag = ['app', 'B', ['lam', 'sort', ['lam', 'v0', ['lam', 'v1', 'v0']]]]
function emit(t) {
  return t === leaf ? tag : ['pi', emit(t[0]), emit(t[1])]
}

// Return unused budget, or -1 on exhaustion before a visit. The
// traversal counts shared subterms twice, just as expanded syntax.
let visits = 0
function alpha(x, budget) {
  if (budget <= 0) return -1
  visits++
  if (typeof x === 'string') return budget-1
  const left = alpha(x[1], budget-1)
  return left < 0 ? -1 : alpha(x[2], left)
}

// After an inconclusive quick check, retry both product children with
// one less conversion fuel and a fresh 256-node budget on each side.
function compare(x, fuel) {
  if (fuel <= 0) return false
  if (alpha(x, 256) >= 0) return true
  assert.equal(x[0], 'pi')
  return compare(x[1], fuel-1) && compare(x[2], fuel-1)
}

function profile(t) {
  if (t === leaf) return {h:0, l:0, r:0, n:0, e:0}
  const a = profile(t[0]), b = profile(t[1])
  const n = 1+a.n+b.n
  const e = n <= 24 ? 0 : 1+Math.max(a.e, b.e)
  return {h:1+Math.max(a.h,b.h), l:1+a.l, r:1+b.r, n, e}
}

let cases = 0, misses = 0, excess = 0
function test(t, k = 0) {
  cases++
  const {h,l,r,n,e} = profile(t)
  assert.ok(Math.max(0,h-24) <= e && e <= Math.max(0,h-4))
  assert.ok(e <= Math.max(0,n-24))
  const body = emit(t), statement = ['pi', body, body]
  const size = 10*n+9
  assert.equal(alpha(body, size), 0)
  assert.equal(alpha(body, size-1), -1)
  const retry = 2*size+1 > 256 ? 1+e : 0
  assert.ok(compare(statement, 1+retry))
  assert.ok(!compare(statement, retry))
  const old = Math.max(9,5+k,5+r)
  const price = Math.max(old,2+retry)
  assert.equal(price, Math.max(old,3+e))
  assert.ok(price-old <= Math.max(0,n-30))
  if (price > old) misses++
  excess = Math.max(excess,price-old)
  return {h,l,r,n,price}
}

const all = [[leaf]]
for (let n = 1; n <= 8; n++) {
  const ts = []
  for (let j = 0; j < n; j++)
    for (const a of all[j]) for (const b of all[n-1-j]) ts.push(fork(a,b))
  all.push(ts)
}
for (const trees of all) for (const t of trees) test(t)
const exhaustive = cases
assert.equal(exhaustive, 2056)
for (let n = 0; n <= 96; n++) {
  const a = test(extend(n)), b = test(right(n))
  assert.equal(a.price, Math.max(9,n-21))
  assert.equal(b.price, Math.max(9,n+5))
  if (n >= 31) assert.equal(b.price-a.price, 26)
}

for (let h = 31; h <= 96; h++) {
  assert.deepEqual(test(low(h-31)), {h,l:h,r:1,n:h+26,price:h-21})
  assert.deepEqual(test(high(h-31)), {h,l:h,r:1,n:h+26,price:h-1})
  for (let i = 0; i <= 20; i++)
    assert.deepEqual(test(sample(h,i)), {h,l:h,r:1,n:h+20,price:h-21+i})
}

let state = 0x24be513
function random(n) {
  state ^= state << 13
  state ^= state >>> 17
  state ^= state << 5
  return Math.floor((state >>> 0) * n / 2**32)
}
function generate(n) {
  if (!n) return leaf
  const l = random(2) ? n-1 : random(n)
  return fork(generate(l), generate(n-1-l))
}
const seeded = 4096
for (let i = 0; i < seeded; i++) {
  const t = extend(random(51),generate(random(80)))
  test(t,random(25))
}

const stats = {exhaustive, seeded, cases, visits, misses, excess}
if (process.argv.includes('--check')) {
  assert.deepEqual(stats, {exhaustive:2056, seeded:4096, cases:7864,
    visits:161593765, misses:4410, excess:86})
}
if (process.argv.includes('--emit')) {
  // Emit independent finite controls against public inference. Spell
  // out the entire tree to avoid depending on the Rocq witness function.
  function print(t) {
    return t === leaf ? 'leaf' : '(fork ' + print(t[0]) + ' ' + print(t[1]) + ')'
  }
  console.log('From Stdlib Require Import List.\nFrom LeanPort Require Import Syntax Checker.')
  console.log('From Joint Require Import ShapeBase BodyChecks.\nImport ListNotations.')
  console.log('Definition trial t f := infer f ds [] empty_context (gate t 0 true 0 true).')
  const family = [extend(30), extend(31), ...Array.from({length:21}, (_, i) => sample(31,i))]
  family.forEach((t, i) => {
    const {r,e} = profile(t)
    const fuel = Math.max(9,5+r,3+e)
    console.log('Definition t' + i + ' := ' + print(t) + '.')
    console.log('Example early' + i + ' : trial t' + i + ' ' + (fuel-1) +
      ' = Decline OutOfFuel. Proof. vm_compute. reflexivity. Qed.')
    console.log('Example exact' + i + ' : trial t' + i + ' ' + fuel +
      ' = Accept (ShapeBase.target t' + i + ' 0 true 0 true). Proof. vm_compute. reflexivity. Qed.')
  })
} else console.log(JSON.stringify(stats))
