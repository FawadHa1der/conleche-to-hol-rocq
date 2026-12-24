// Independent finite controls. A word is a stack of pending unary calls.
// Each stored body ends at its argument, with zero or two calls in front.
import assert from 'node:assert/strict'

const normal = 100_000, eager = 1_000_000
function simulate(n, fuel, cap) {
  const table = Array.from({ length: n + 1 }, (_, i) => i === 0 ? [] : [i - 1, i - 1])
  const stack = [n]
  let rounds = 0, beta = 0
  while (rounds < cap) {
    ++rounds
    if (fuel < beta + 1) return null
    if (!stack.length) return rounds
    if (fuel < beta + 2) return null
    const head = stack.pop()
    stack.push(...table[head])
    beta = 1
  }
  return null
}

let comparisons = 0
for (let n = 0; n <= 20; ++n) {
  const price = 2 ** (n + 1)
  for (const cap of [price - 1, price, price + 1, normal, eager]) {
    for (let fuel = 0; fuel <= 4; ++fuel) {
      const expected = price <= cap && fuel >= (n ? 3 : 2) ? price : null
      assert.equal(simulate(n, fuel, cap), expected)
      ++comparisons
    }
  }
}
assert.equal(simulate(16, 3, normal), null)
assert.equal(simulate(16, 3, eager), 131072)

// Search the smaller alias grammar's proved envelopes, not arbitrary programs.
function first(multiplier) {
  for (let size = 1; size <= 633; ++size) {
    for (let n = 1; n <= size; ++n) {
      const k = size - n
      const delta = n * multiplier(k)
      if (normal <= delta && delta < eager) return size
    }
  }
}
assert.equal(first(k => k + 1), 632)
assert.equal(first(k => Math.max(1, k)), 633)
console.log({ comparisons, compositionRounds: simulate(16, 3, eager), raw: 632, typed: 633 })
