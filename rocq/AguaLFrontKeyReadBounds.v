(** A syntactic bounds checker for the key classifier's input reads.
    The checker establishes available physical bytes, not semantic results. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLByteCommand
 AguaLFrontReadOnlyExpr AguaLFrontReadOnlySafe.
Import ListNotations X64Words X64CompilerBin AguaL AguaLByteCommand
 AguaLFrontReadOnlyExpr AguaLFrontReadOnlySafe.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontKeyReadBounds.
Definition keyAddress e:=match e with Binary BAdd(Var 0)(Const offset)=>Some offset|_=>None end.
Lemma key_address_exact e offset:keyAddress e=Some offset ->e=Binary BAdd(Var 0)(Const offset).
Proof.
 unfold keyAddress;intro Eq.
 repeat match type of Eq with context[match ?x with _=>_ end]=>destruct x eqn:?;try discriminate end.
 inversion Eq;subst;reflexivity.
Qed.
Fixpoint keyExprBound bound e:=match e with
 |Const _|Var _=>true
 |Binary _ a b=>keyExprBound bound a&&keyExprBound bound b
 |Ld8 a i=>Nat.eqb a 243&&match keyAddress i with Some offset=>U offset<=?bound|None=>false end
 |_=>false end.
Fixpoint keyCondBound bound c:=match c with
 |Compare _ a b=>keyExprBound bound a&&keyExprBound bound b
 |CAnd a b|COr a b=>keyCondBound bound a&&keyCondBound bound b
 |CNot a=>keyCondBound bound a end.
Local Opaque word byte U W B UB add eqb.
Lemma offset_read_bound s offset bound:
 U offset<=bound ->U(locals s 0%nat)+bound<Z.of_nat(List.length(bytes(heap s)243)) ->
 0<=U(add(locals s 0%nat)offset)<Z.of_nat(List.length(bytes(heap s)243)).
Proof.
 intros Offset Size;pose proof(U_range(locals s 0%nat));pose proof(U_range offset).
 pose proof(U_range(add(locals s 0%nat)offset))as Range.
 rewrite add_unsigned in Range|-*.
 pose proof(Z.mod_le(U(locals s 0%nat)+U offset)wordModulus ltac:(lia)ltac:(unfold wordModulus;lia));lia.
Qed.
Theorem key_expr_bound_safe bound e s:keyExprBound bound e=true ->
 U(locals s 0%nat)+bound<Z.of_nat(List.length(bytes(heap s)243)) ->ReadSafe e s.
Proof.
 induction e;cbn[keyExprBound ReadSafe];intros Checked Size;try discriminate;try exact I.
 - apply andb_true_iff in Checked as[A B];split;[apply IHe1|apply IHe2];assumption.
 - apply andb_true_iff in Checked as[Array Offset];apply Nat.eqb_eq in Array;subst n.
   destruct(keyAddress e)as[offset|]eqn:Address;[|discriminate].
   apply key_address_exact in Address;subst e;cbn[ReadSafe readExpr evalBin].
   split;[auto|];apply Z.leb_le in Offset.
   apply getZ_exists_bound;apply offset_read_bound with(bound:=bound);assumption.
Qed.
Theorem key_cond_bound_safe bound c s:keyCondBound bound c=true ->
 U(locals s 0%nat)+bound<Z.of_nat(List.length(bytes(heap s)243)) ->CondSafe c s.
Proof.
 induction c;cbn[keyCondBound CondSafe];intros Checked Size.
 - apply andb_true_iff in Checked as[A B];split;eapply key_expr_bound_safe;eassumption.
 - apply andb_true_iff in Checked as[A B];split;[apply IHc1;assumption|intro;apply IHc2;assumption].
 - apply andb_true_iff in Checked as[A B];split;[apply IHc1;assumption|intro;apply IHc2;assumption].
 - apply IHc;assumption.
Qed.
End AguaLFrontKeyReadBounds.
Print Assumptions AguaLFrontKeyReadBounds.key_cond_bound_safe.
