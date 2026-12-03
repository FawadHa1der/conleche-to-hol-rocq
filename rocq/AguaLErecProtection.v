(** Source-only draft: a decidable statement footprint protects EREC and
    CTL[129]. Calls must belong to the same statically checked closure. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words.
From ConLeche Require Import AguaL.
From ConLeche Require Import AguaLErecProtectedIndex.
Import ListNotations X64Words AguaL AguaLErecProtectedIndex.
Unset Implicit Arguments.
Module AguaLErecProtection.
Definition plainSafe a index:=negb(Nat.eqb a 136)&&(negb(Nat.eqb a 1)||safeIndex index).
Definition tierSafe a:=negb(Nat.eqb a 136)&&negb(Nat.eqb a 1).
Fixpoint protects(calls:string->bool)c:=match c with
 |Skip|Assign _ _|St8 _ _ _|Break|Return _|Stop _|GSet _ _|Scan8 _ _ _ _ _=>true
 |St64 a index _=>plainSafe a index
 |St64T a _ _ _|St32T a _ _ _=>tierSafe a
 |Seq first second|Ite _ first second=>protects calls first&&protects calls second
 |While _ body=>protects calls body
 |Call _ name _=>calls name
 |_=>false end.
Definition Closed calls p:=forall name fd,calls name=true->lookup p name=Some fd->protects calls(body fd)=true.
Definition programCheck calls(p:program):=forallb(fun entry=>negb(calls(fst entry))||protects calls(body(snd entry)))p.
Theorem checked_closed calls p:programCheck calls p=true->Closed calls p.
Proof.
 induction p as[|[name fd]rest IH];intros Program selected found Allowed Lookup;[discriminate|].
 cbn[programCheck forallb fst snd]in Program;apply andb_true_iff in Program as[Head Tail].
 cbn[lookup]in Lookup;destruct(String.eqb selected name)eqn:Equal.
 - apply String.eqb_eq in Equal;subst selected;injection Lookup as Same;subst found;rewrite Allowed in Head;exact Head.
 - exact(IH Tail selected found Allowed Lookup).
Qed.
Lemma plain_allowed a index s value:plainSafe a index=true->evalE index s=Ok value->
 tier0 a<>tier0 136/\(tier0 a<>tier0 1\/value<>W 129%Z).
Proof.
 intros Safe Run;apply andb_true_iff in Safe as[Array Cell].
 apply Bool.negb_true_iff in Array;apply Nat.eqb_neq in Array.
 split;[intro Equal;apply(f_equal arr)in Equal;contradiction|].
 apply orb_true_iff in Cell as[Control|Index].
 - apply Bool.negb_true_iff in Control;apply Nat.eqb_neq in Control.
   left;intro Equal;apply(f_equal arr)in Equal;contradiction.
 - right;exact(sound index s value Index Run).
Qed.
Lemma tier_allowed a tier:tierSafe a=true->tierA a tier<>tier0 136/\tierA a tier<>tier0 1.
Proof.
 intro Safe;apply andb_true_iff in Safe as[A B].
 apply Bool.negb_true_iff in A,B;apply Nat.eqb_neq in A,B.
 split;intro Equal;apply(f_equal arr)in Equal;cbn[arr tierA tier0]in Equal;contradiction.
Qed.
End AguaLErecProtection.
Print Assumptions AguaLErecProtection.checked_closed.
