(** Finite read footprint and exact consumed lengths of scalar escape decoding. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import AguaLFrontHexScalar AguaLFrontEscapeScalar.
Import AguaLFrontHexScalar AguaLFrontEscapeScalar.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontEscapeScalarFacts.
Lemma escape_scalar_agree fetch other :
 (forall offset,1<=offset<=11 -> fetch offset=other offset) ->
 escapeOneScalar fetch=escapeOneScalar other.
Proof.
 intro Same;unfold escapeOneScalar,escapeSurScalar;
 rewrite (Same 1),(Same 2),(Same 3),(Same 4),(Same 5),(Same 6),
 (Same 7),(Same 8),(Same 9),(Same 10),(Same 11) by lia;reflexivity.
Qed.
Lemma escape_scalar_consumed fetch cp consumed : escapeOneScalar fetch=Some(cp,consumed) ->
 consumed=2 \/ consumed=6 \/ consumed=12.
Proof.
 unfold escapeOneScalar,escapeSurScalar.
 repeat match goal with
 | |-context[if ?c then _ else _]=>destruct c
 | |-context[hexScalar4 ?a ?b ?c ?d]=>destruct(hexScalar4 a b c d)
 | |-context[hexScalar3 ?a ?b ?c]=>destruct(hexScalar3 a b c)
 end;intro Run;try discriminate;injection Run as CP Count;subst consumed;auto.
Qed.
Print Assumptions escape_scalar_agree.
Print Assumptions escape_scalar_consumed.
End AguaLFrontEscapeScalarFacts.
