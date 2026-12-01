(** Join physically published source segments and retain earlier segments
    through the suffix traversal. The bounds rule out machine wraparound. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory AguaLPrepRest AguaLPrepRestBounds AguaLPrepRestFrame AguaLPrepareOutput.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLPrepRest AguaLPrepRestBounds AguaLPrepRestFrame AguaLPrepareOutput.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module AguaLPrepareOutputJoin.
Local Opaque U W add readWord.
Fixpoint advance index n:=match n with O=>index|Datatypes.S k=>advance(add index(W 1))k end.
Theorem advance_value n:forall index,U index+Z.of_nat n<wordModulus->U(advance index n)=U index+Z.of_nat n.
Proof.
 induction n as[|n IH];intros index Bound;[cbn[advance];lia|].
 cbn[advance];rewrite Nat2Z.inj_succ in Bound.
 assert(Next:U(add index(W 1))=U index+1)by(apply prep_rest_increment;lia).
 rewrite IH by(rewrite Next;lia);rewrite Next,Nat2Z.inj_succ;lia.
Qed.
Theorem advance_zero n bound:U bound=Z.of_nat n->advance(W 0)n=bound.
Proof. intro Bound;assert(Zero:U(W 0)=0)by(rewrite U_W;reflexivity). apply U_injective;rewrite advance_value;rewrite Zero;pose proof(U_range bound);lia. Qed.
Theorem append_output front:forall m out index declarations rest,
 PreparationOutput m out index declarations front->
 PreparationOutput m out(advance index(List.length front))declarations rest->
 PreparationOutput m out index declarations(front++rest).
Proof.
 induction front as[|head front IH];intros m out index declarations rest First Last;[exact Last|].
 cbn[PreparationOutput]in First;destruct First as[Head Tail];cbn[app PreparationOutput];split;[exact Head|].
 apply(IH m out(add index(W 1))declarations rest Tail);exact Last.
Qed.
Theorem frame output:forall m final out index bound declarations,
 U index+Z.of_nat(List.length output)<=U bound->PreparationOutput m out index declarations output->
 (forall query,U query<U bound->readWord final(tier0 200)(add out query)=readWord m(tier0 200)(add out query))->
 PreparationOutput final out index declarations output.
Proof.
 induction output as[|head output IH];intros m final out index bound declarations End Before Same;[exact I|].
 cbn[PreparationOutput]in Before|-*;destruct Before as[Head Tail];split.
 - rewrite Same by(cbn[List.length]in End;rewrite Nat2Z.inj_succ in End;lia);exact Head.
 - apply(IH m final out(add index(W 1))bound declarations);try assumption.
   cbn[List.length]in End;rewrite Nat2Z.inj_succ in End.
   rewrite prep_rest_increment by(pose proof(U_range bound);lia);lia.
Qed.
Theorem rest_prefix n m out used next index declarations output start:
 U out+U index+Z.of_nat n<wordModulus->U next<=U index->U start+Z.of_nat(List.length output)<=U next->
 PreparationOutput m out start declarations output->
 PreparationOutput(snd(prepRestResult n m out used next index))out start declarations output.
Proof.
 intros Small Order End Before;apply(frame output m _ out start next declarations End Before);intros query BeforeNext.
 apply prep_rest_outside;[exact Small|exact Order|left].
 assert(Address:U(add out query)=U out+U query).
 { rewrite add_unsigned;apply Z.mod_small;pose proof(U_range out);pose proof(U_range query);lia. }
 rewrite Address;lia.
Qed.
End AguaLPrepareOutputJoin.
Print Assumptions AguaLPrepareOutputJoin.rest_prefix.
