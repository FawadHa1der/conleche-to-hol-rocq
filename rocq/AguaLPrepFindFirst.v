(** First-match semantics of the exact physical preparation search, including
    the unsuccessful scan and the nonzero encoding of a successful index. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLPrepRestBounds AguaLDeclDeclares AguaLPrepFind.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLPrepRestBounds AguaLDeclDeclares AguaLPrepFind.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPrepFindFirst.
Definition prepCandidate m used key index:=X64Words.eqb(readWord m(tier0 200)(add used index))(W 0)&&declDeclares m index key.
Lemma prep_find_step n m used key index:
 prepFindResult(Datatypes.S n)m used key index=
 if prepCandidate m used key index then add index(W 1)else prepFindResult n m used key(add index(W 1)).
Proof. unfold prepCandidate;cbn[prepFindResult];destruct(X64Words.eqb(readWord m(tier0 200)(add used index))(W 0));reflexivity. Qed.
Local Opaque U W add readWord declDeclares prepCandidate.
Theorem prep_find_first n m used key index:
 U index+Z.of_nat n<wordModulus->
 (prepFindResult n m used key index=W 0/\
  forall candidate,U index<=U candidate<U index+Z.of_nat n->prepCandidate m used key candidate=false)\/
 exists chosen,prepFindResult n m used key index=add chosen(W 1)/\
  U index<=U chosen<U index+Z.of_nat n/\prepCandidate m used key chosen=true/\
  forall candidate,U index<=U candidate<U chosen->prepCandidate m used key candidate=false.
Proof.
 revert index;induction n as[|n IH];intros index Small.
 - left;split;[reflexivity|intros candidate Range;cbn in Range;lia].
 - rewrite prep_find_step;destruct(prepCandidate m used key index)eqn:Selected.
   + right;exists index;split;[reflexivity|split;[rewrite Nat2Z.inj_succ;lia|split;[exact Selected|intros candidate Range;lia]]].
   + assert(Next:U(add index(W 1))=U index+1)by(apply prep_rest_increment;rewrite Nat2Z.inj_succ in Small;lia).
     destruct(IH(add index(W 1))ltac:(rewrite Next;rewrite Nat2Z.inj_succ in Small;lia))as[[NoResult None]|(chosen & Result & Range & Match & First)].
     * left;split;[exact NoResult|intros candidate Range].
       destruct(Z.eq_dec(U candidate)(U index))as[Same|After].
       -- assert(candidate=index)by(apply U_injective;exact Same);subst candidate;exact Selected.
       -- apply None;rewrite Next;rewrite Nat2Z.inj_succ in Range;lia.
     * right;exists chosen;split;[exact Result|split;[rewrite Next in Range;rewrite Nat2Z.inj_succ;lia|split;[exact Match|intros candidate Before]]].
       destruct(Z.eq_dec(U candidate)(U index))as[Same|After].
       -- assert(candidate=index)by(apply U_injective;exact Same);subst candidate;exact Selected.
       -- apply First;rewrite Next;lia.
Qed.
Theorem prep_found_nonzero n index chosen:
 U index+Z.of_nat n<wordModulus->U index<=U chosen<U index+Z.of_nat n->add chosen(W 1)<>W 0.
Proof.
 intros Small Range Equal;apply(f_equal U)in Equal;rewrite prep_rest_increment in Equal by lia.
 change(U(W 0))with 0 in Equal;pose proof(U_range chosen);lia.
Qed.
End AguaLPrepFindFirst.
Print Assumptions AguaLPrepFindFirst.prep_find_first.
