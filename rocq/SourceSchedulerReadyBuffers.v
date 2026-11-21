(** Worker-local ready buffers and the historical queue insertion ledger.
    Each fresh delivered record enters one buffer. Removing records from
    a buffer is allowed; copying them to another is not a source operation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerReadyBuffers.
Definition Buffers:=nat->list nat.
Definition set(buffers:Buffers)owner values:Buffers:=fun who=>if who=?owner then values else buffers who.
Definition Valid(ready queued:list nat)(buffers:Buffers):=
 NoDup ready /\ NoDup queued /\ incl queued ready /\
 (forall owner,NoDup(buffers owner)) /\
 (forall owner key,In key(buffers owner)->In key ready /\ ~In key queued /\
   forall other,In key(buffers other)->owner=other).
Definition initial:Buffers:=fun _=>[].
Lemma same buffers owner values:set buffers owner values owner=values.
Proof. unfold set;rewrite Nat.eqb_refl;reflexivity. Qed.
Lemma other buffers owner values who:who<>owner->set buffers owner values who=buffers who.
Proof. intro Different;unfold set;apply Nat.eqb_neq in Different;rewrite Different;reflexivity. Qed.
Lemma joined(first second:list nat):NoDup first->NoDup second->
 (forall key,In key first->~In key second)->NoDup(first++second).
Proof.
 intro Unique;induction Unique as[|head rest Absent Unique IH];intros Tail Apart;[exact Tail|].
 cbn[app];constructor.
 - intro Member;apply in_app_or in Member;destruct Member as[Old|New];[exact(Absent Old)|exact(Apart head(or_introl eq_refl)New)].
 - apply IH;[exact Tail|intros key Member;apply Apart;right;exact Member].
Qed.
Theorem initialized:Valid[][]initial.
Proof. split;[constructor|split;[constructor|split;[intros key Member;contradiction|split;[intro owner;constructor|intros owner key Member;contradiction]]]]. Qed.
Theorem appended ready queued buffers owner key:Valid ready queued buffers->~In key ready->
 Valid(ready++[key])queued(set buffers owner(buffers owner++[key])).
Proof.
 intros[Unique[QueueUnique[QueueIn[Each Owned]]]]Fresh;split.
 - apply joined;[exact Unique|constructor;[intro Member;contradiction|constructor]|].
   intros value Member[Equal|Absent];[subst value;contradiction|contradiction].
 - split;[exact QueueUnique|split].
   + intros value Member;apply in_or_app;left;apply QueueIn;exact Member.
   + split.
     * intro who;destruct(Nat.eq_dec who owner)as[Equal|Different].
       -- subst who;rewrite same;apply joined;[apply Each|constructor;[intro Member;contradiction|constructor]|].
          intros value Member[Equal|Absent];[subst value;apply Fresh;exact(proj1(Owned owner key Member))|contradiction].
       -- rewrite other by exact Different;apply Each.
     * intros who value Member;destruct(Nat.eq_dec who owner)as[Equal|Different].
       -- subst who;rewrite same in Member;apply in_app_or in Member;destruct Member as[Old|[Equal|Absent]];[|subst value|contradiction].
          ++ destruct(Owned owner value Old)as[Included[Apart Sole]];split;[apply in_or_app;left;exact Included|split;[exact Apart|]].
             intros otherOwner At;destruct(Nat.eq_dec otherOwner owner)as[Equal|Different];[congruence|].
             rewrite other in At by exact Different;apply Sole;exact At.
          ++ split;[apply in_or_app;right;left;reflexivity|split].
             ** intro Member;apply Fresh;apply QueueIn;exact Member.
             ** intros otherOwner At;destruct(Nat.eq_dec otherOwner owner)as[Equal|Different];[congruence|].
                rewrite other in At by exact Different;exfalso;apply Fresh;exact(proj1(Owned otherOwner key At)).
       -- rewrite other in Member by exact Different.
          destruct(Owned who value Member)as[Included[Apart Sole]];split;[apply in_or_app;left;exact Included|split;[exact Apart|]].
          intros otherOwner At;destruct(Nat.eq_dec otherOwner owner)as[Equal|NotOwner].
          ++ subst otherOwner;rewrite same in At;apply in_app_or in At;destruct At as[Old|[Equal|Absent]];
             [apply Sole;exact Old|subst value;exfalso;apply Fresh;exact Included|contradiction].
          ++ rewrite other in At by exact NotOwner;apply Sole;exact At.
Qed.
Theorem shrunk ready queued buffers owner kept:Valid ready queued buffers->NoDup kept->incl kept(buffers owner)->
 Valid ready queued(set buffers owner kept).
Proof.
 intros[Unique[QueueUnique[QueueIn[Each Owned]]]]Distinct Subset;split;[exact Unique|split;[exact QueueUnique|split;[exact QueueIn|split]]].
 - intro who;destruct(Nat.eq_dec who owner)as[Equal|Different];[subst who;rewrite same;exact Distinct|rewrite other by exact Different;apply Each].
 - intros who key Member.
   assert(Before:In key(buffers who)).
   {destruct(Nat.eq_dec who owner)as[Equal|Different];[subst who;rewrite same in Member;apply Subset;exact Member|rewrite other in Member by exact Different;exact Member]. }
   destruct(Owned who key Before)as[Included[Apart Sole]];split;[exact Included|split;[exact Apart|]].
   intros otherOwner At;apply Sole;destruct(Nat.eq_dec otherOwner owner)as[Equal|Different].
   + subst otherOwner;rewrite same in At;apply Subset;exact At.
   + rewrite other in At by exact Different;exact At.
Qed.
End SourceSchedulerReadyBuffers.
Print Assumptions SourceSchedulerReadyBuffers.appended.
