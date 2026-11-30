(** The three actual pool-word comparisons recognize exactly the source
    byte component "rec", including the stored length check. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaPool AguaLArenaNamePoolBytes.
Import ListNotations X64Words AguaL AguaLArenaPool AguaLArenaNamePoolBytes.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLNameRecPool.
Definition recPoolBytes m offset:=
 eqb(poolRead m offset)(W 114)&&
 (eqb(poolRead m(add offset(W 1)))(W 101)&&eqb(poolRead m(add offset(W 2)))(W 99)).
Definition recPoolMatch m offset length:=if eqb length(W 3)then recPoolBytes m offset else false.
Local Opaque U W add eqb poolRead.
Lemma word_natural_comparison value n:Z.of_nat n<wordModulus->
 eqb value(W(Z.of_nat n))=Nat.eqb(Z.to_nat(U value))n.
Proof.
 intro Bound;apply Bool.eq_true_iff_eq;rewrite eqb_spec,Nat.eqb_eq;split.
 - intro Equal;subst value;rewrite U_W,Z.mod_small by lia;apply Nat2Z.id.
 - intro Equal;apply U_injective;rewrite U_W,Z.mod_small by lia;pose proof(U_range value);lia.
Qed.
Theorem rec_pool_match m offset length:
 recPoolMatch m offset length=Syntax.NameComponent_eqb(namePoolBytes m offset length)[114%nat;101%nat;99%nat].
Proof.
 unfold recPoolMatch;destruct(eqb length(W 3))eqn:Length.
 - apply eqb_spec in Length;subst length.
   unfold namePoolBytes;change(Z.to_nat(U(W 3)))with 3%nat;cbn[seq map Syntax.NameComponent_eqb].
   rewrite add_zero;unfold recPoolBytes.
   rewrite(word_natural_comparison _ 114 ltac:(unfold wordModulus;lia)),
     (word_natural_comparison _ 101 ltac:(unfold wordModulus;lia)),
     (word_natural_comparison _ 99 ltac:(unfold wordModulus;lia));now rewrite Bool.andb_true_r.
 - apply Bool.eq_true_iff_eq;split;[discriminate|].
   intro Match;apply Syntax.NameComponent_eqb_eq in Match.
   apply(f_equal (@List.length nat))in Match;rewrite name_pool_bytes_length in Match;cbn[List.length]in Match.
   assert(length=W 3)by(apply U_injective;pose proof(U_range length);change(U length=3);lia).
   subst length;rewrite X64Words.eqb_refl in Length;discriminate.
Qed.
End AguaLNameRecPool.
Print Assumptions AguaLNameRecPool.rec_pool_match.
