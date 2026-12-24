// Finite set experiment. Run with node experiment.mjs. No prover files are read.
// A field is a proposition token p. Its constructor lives at index f[p].
// Proof irrelevance identifies all constructed proofs at a given index.
// Thus a deterministic recursor has just one output per observed index.
// These tables model the computation equation only, without universe or
// typing judgments. The final controls use a toy identity wrapper.
import assert from 'node:assert/strict'

const range = n => Array.from({length: n}, (_, i) => i)
// There is one function from the empty set, even to itself.
const tables = (n, k) => range(k ** n).map(code =>
  range(n).map(i => Math.floor(code / k ** i) % k))
const solves = (f, b, r) => f.every((i, p) => r[i] === b[p])
const agrees = (f, b) => f.every((i, p) =>
  f.every((j, q) => i !== j || b[p] === b[q]))

const counts = {
  maps: 0, injective: 0, mapsMissingIndices: 0, totalLeftInverses: 0,
  minors: 0, factorable: 0, totalBinarySolutions: 0,
  legalDependentMinors: 0, observedOnly: 0,
  matchingCalls: 0, mismatchedCalls: 0
}

// A raw constructor dispatch reads the field. The agreement check also
// checks that the supplied index names the constructor's actual fibre.
const raw = (b, i, p) => b[p]
const checked = (f, b, i, p) => f[p] === i ? raw(b, i, p) : undefined

// Each index independently allows {}, {0}, {1} or {0,1}.
const allows = (mask, bit) => Boolean(mask & (1 << bit))
const size = mask => Number(allows(mask, 0)) + Number(allows(mask, 1))

for (const n of range(5)) for (const m of range(5)) {
  const fields = range(n)
  const indices = range(m)
  const minors = tables(n, 2)
  const total = tables(m, 2)
  const motives = tables(m, 4)
  const inverses = tables(m, n)
  for (const f of tables(n, m)) {
    const image = indices.filter(i => f.includes(i))
    const missing = indices.filter(i => !f.includes(i))
    const packed = f.map(i => image.indexOf(i))
    const injective = new Set(f).size === n
    counts.maps++
    if (injective) counts.injective++
    if (missing.length) counts.mapsMissingIndices++

    // Recover each original field on the observed fibres. Outside the
    // image, a total left inverse must still choose some field token.
    const partial = tables(image.length, n).filter(r => solves(packed, fields, r))
    const full = inverses.filter(r => solves(f, fields, r))
    assert.equal(partial.length, Number(injective))
    assert.equal(full.length, partial.length * n ** missing.length)
    counts.totalLeftInverses += full.length

    const observed = tables(image.length, 2)
    let successes = 0
    for (const b of minors) {
      counts.minors++
      const onImage = observed.filter(r => solves(packed, b, r))
      const everywhere = total.filter(r => solves(f, b, r))
      assert.equal(onImage.length, Number(agrees(f, b)))
      assert.equal(everywhere.length, onImage.length * 2 ** missing.length)
      if (onImage.length) successes++
      counts.totalBinarySolutions += everywhere.length

      // Vary the allowed results with the index. A legal minor imposes
      // no constraint on an index where there is no constructor.
      for (const motive of motives) {
        if (!f.every((i, p) => allows(motive[i], b[p]))) continue
        counts.legalDependentMinors++
        const restricted = onImage.filter(r => r.every((bit, j) => allows(motive[image[j]], bit)))
        const extensions = everywhere.filter(r => r.every((bit, i) => allows(motive[i], bit)))
        const choices = missing.reduce((k, i) => k * size(motive[i]), 1)
        assert.equal(restricted.length, onImage.length)
        assert.equal(extensions.length, restricted.length * choices)
        if (restricted.length && !extensions.length) counts.observedOnly++
      }

      for (const p of fields) for (const i of indices) {
        const answer = checked(f, b, i, p)
        assert.equal(raw(b, i, p), b[p])
        if (i === f[p]) {
          counts.matchingCalls++
          assert.equal(answer, b[p])
          for (const r of everywhere) assert.equal(answer, r[i])
        } else {
          counts.mismatchedCalls++
          assert.equal(answer, undefined)
        }
      }
    }
    assert.equal(successes, 2 ** image.length)
    assert.equal(successes === minors.length, injective)
    counts.factorable += successes
  }
}

// Two proposition tokens and a minor that distinguishes them.
// Hidden has no explicit index, represented by the sole element of a unit set.
const b = [0, 1]
const direct = [0, 1]
const wrapped = direct.map(arg => ({fn: 'id', arg}))
const normalize = x => x.fn === 'id' ? x.arg : x
const displayed = xs => xs.every((x, p) => x === p)
const hidden = [0, 0]
assert.ok(displayed(direct))
assert.ok(!displayed(wrapped))
assert.deepEqual(wrapped.map(normalize), direct)
assert.ok(solves(direct, b, b) && solves(wrapped.map(normalize), b, b))
assert.ok(!tables(1, 2).some(r => solves(hidden, b, r)))
assert.ok(tables(1, 2).some(r => solves(hidden, [1, 1], r)))

// An injective permutation needs the inverse permutation. Taking the
// minor at the index verbatim works for the identity but fails here.
assert.ok(!solves([1, 0], b, b))
assert.ok(solves([1, 0], b, [1, 0]))
// The raw branch still fires with the wrong index. Reading the erased
// proof at that index would yield the other bit.
assert.equal(raw(b, 1, 0), 0)
assert.equal(checked(direct, b, 1, 0), undefined)
assert.equal(b[1], 1)

assert.equal(counts.maps, 499)
assert.equal(counts.injective, 89)
assert.equal(counts.minors, 6609)
assert.ok(counts.observedOnly > 0)
console.log('Finite tables with field and index counts from 0 through 4', counts)
console.log('Direct, Wrapped, Hidden, permutation and wrong-index controls passed')
