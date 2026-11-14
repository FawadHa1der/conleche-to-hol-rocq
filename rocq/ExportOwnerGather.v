(** The actual coordinator gather recursion checks replies against the bytes
    it sent, preserving the source prefix evidence and exact final length. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ExportOwnerReply ExportRoundsZero.
Import ListNotations ExportOwnerReply.
Unset Implicit Arguments.
Module ExportOwnerGather.
Definition Prefix A(Q:nat->list nat->A->Prop)bs(acc:list A):=
 forall i b v,nth_error bs i=Some b->nth_error acc i=Some v->Q i b v.
Fixpoint run A Q bs(dflt:forall i,option{v:A|forall b,Q i b v})rs acc:=match rs with
 |[]=>if length acc=?length bs then Some acc else None
 |reply::rest=>match choose A Q bs(length acc)dflt reply with
   |Some v=>run A Q bs dflt rest(acc++[v])|None=>None end end.
Definition go A Q bs replies dflt acc:=run A Q bs dflt(skipn(length acc)replies)acc.
Theorem source A Q bs replies dflt acc:go A Q bs replies dflt acc=
 if length acc<?length replies then
 match choose A Q bs(length acc)dflt(nth(length acc)replies None)with
 |Some v=>go A Q bs replies dflt(acc++[v])|None=>None end
 else if length acc=?length bs then Some acc else None.
Proof.
 unfold go;destruct(length acc<?length replies)eqn:Inside.
 - apply Nat.ltb_lt in Inside;rewrite(ExportRoundsZero.skip_cons _ None replies(length acc)Inside);cbn[run].
   destruct(choose A Q bs(length acc)dflt(nth(length acc)replies None));[rewrite length_app;cbn[length];rewrite Nat.add_1_r;reflexivity|reflexivity].
 - apply Nat.ltb_ge in Inside;rewrite skipn_all2 by exact Inside;reflexivity.
Qed.
Lemma push A Q bs acc v:Prefix A Q bs acc->(forall b,nth_error bs(length acc)=Some b->Q(length acc)b v)->Prefix A Q bs(acc++[v]).
Proof.
 intros Before Current i b x Found At;destruct(Nat.lt_ge_cases i(length acc))as[Old|New].
 - rewrite nth_error_app1 in At by exact Old;apply Before with(i:=i);assumption.
 - rewrite nth_error_app2 in At by exact New.
   assert(Last:i=length acc).
   {assert(i-length acc<length[v])by(apply nth_error_Some;rewrite At;discriminate);cbn[length]in H;lia. }
   subst i;rewrite Nat.sub_diag in At;injection At as Equal;subst x;apply Current;exact Found.
Qed.
Theorem run_correct A Q bs dflt rs:forall acc vs,Prefix A Q bs acc->run A Q bs dflt rs acc=Some vs->
 length vs=length bs/\Prefix A Q bs vs.
Proof.
 induction rs as[|reply rest IH];intros acc vs Checked Run;cbn[run]in Run.
 - destruct(length acc=?length bs)eqn:Size;[|discriminate];apply Nat.eqb_eq in Size;injection Run as Equal;subst vs;auto.
 - destruct(choose A Q bs(length acc)dflt reply)as[v|]eqn:Chosen;[|discriminate].
   apply IH with(acc:=acc++[v]);[apply push;[exact Checked|intros b Found;eapply choose_sound;[exact Found|exact Chosen]]|exact Run].
Qed.
Theorem gathered A Q bs replies dflt vs:go A Q bs replies dflt[]=Some vs->length vs=length bs/\Prefix A Q bs vs.
Proof. apply run_correct;intros i b v Found At;destruct i;discriminate. Qed.
End ExportOwnerGather.
Print Assumptions ExportOwnerGather.source.
Print Assumptions ExportOwnerGather.gathered.
