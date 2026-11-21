(** Ownership projection of the source installer: a successful tryTake
    grants one active installation; finishing consumes that ownership.
    Intervening result computation, promise publication and wait signaling
    are separate refinements and cannot grant another claim. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import SourceInstallRecordState SourceInstallClaimValues.
Import ListNotations.
Unset Implicit Arguments.
Module SourceInstallClaimOwnership.
Module R:=SourceInstallRecordState.
Module K:=SourceInstallClaimValues.
Definition replace(owners:nat->option nat)owner value:=fun w=>if w=?owner then value else owners w.
Lemma same owners owner value:replace owners owner value owner=value.
Proof. unfold replace;rewrite Nat.eqb_refl;reflexivity. Qed.
Lemma other owners owner value w:w<>owner->replace owners owner value w=owners w.
Proof. intro Different;unfold replace;apply Nat.eqb_neq in Different;rewrite Different;reflexivity. Qed.
Section Payload.
Context(V:Type).
Record State:=mkState{values:list(R.RecordState V);owners:nat->option nat}.
Definition initial n:=mkState(repeat(R.Free V)n)(fun _=>None).
Definition claim owner key s:=match owners s owner with
 |Some _=>None|None=>let(answer,next):=R.tryTake V(values s)key in
 Some(mkState next(if answer then replace(owners s)owner(Some key)else owners s),answer)end.
Definition finish owner q s:=match owners s owner with
 |None=>None|Some key=>Some(mkState(R.publish V(values s)key q)(replace(owners s)owner None),key)end.
Definition Valid released s:=NoDup released /\
 (forall key,In key released->K.Nonfree V(values s)key) /\
 (forall owner key,owners s owner=Some key->K.Nonfree V(values s)key /\ ~In key released) /\
 (forall first second key,owners s first=Some key->owners s second=Some key->first=second).
Theorem initialized n:Valid[](initial n).
Proof. split;[constructor|split;[intros key Member;contradiction|split;intros;discriminate]]. Qed.
Theorem claimed released s owner key out answer:Valid released s->claim owner key s=Some(out,answer)->Valid released out.
Proof.
 intros Before Run;unfold claim in Run;destruct(owners s owner)as[held|]eqn:Idle;[discriminate|].
 destruct(R.tryTake V(values s)key)as[won next]eqn:Take;destruct won.
 - injection Run as Out Reply;subst out answer.
   assert(Won:fst(R.tryTake V(values s)key)=true)by(rewrite Take;reflexivity).
   destruct(K.succeeded V(values s)key Won)as[Free Next];rewrite Take in Next;cbn[snd]in Next.
   destruct Before as[Unique[Released[Active Injective]]].
   assert(Frame:forall index,K.Nonfree V(values s)index->K.Nonfree V next index).
   {intros index Nonfree;pose proof(K.taken_nonfree V(values s)key index Nonfree)as Good;rewrite Take in Good;exact Good. }
   assert(New:K.Nonfree V next key).
   {rewrite Next;exists(R.Taken V);split;[eapply K.same;exact Free|discriminate]. }
   assert(Fresh:~In key released).
   {intro Member;exact(K.fresh V(values s)key(Released key Member)Free). }
   assert(Unowned:forall worker,owners s worker<>Some key).
   {intros worker Held;exact(K.fresh V(values s)key(proj1(Active worker key Held))Free). }
   split;[exact Unique|split;[intros index Member;apply Frame,Released;exact Member|split]].
   + intros worker index Held;cbn[owners]in Held;cbn[values];destruct(Nat.eq_dec worker owner)as[->|Different].
     * rewrite same in Held;injection Held as Equal;subst index;split;assumption.
     * rewrite other in Held by exact Different;destruct(Active worker index Held)as[Good Missing];split;[apply Frame;exact Good|exact Missing].
   + intros first second index First Second;cbn[owners]in First,Second.
     destruct(Nat.eq_dec first owner)as[->|FirstOther];destruct(Nat.eq_dec second owner)as[->|SecondOther].
     * reflexivity.
     * rewrite same in First;rewrite other in Second by exact SecondOther;injection First as Equal;subst index;exfalso;apply(Unowned second);exact Second.
     * rewrite other in First by exact FirstOther;rewrite same in Second;injection Second as Equal;subst index;exfalso;apply(Unowned first);exact First.
     * rewrite other in First by exact FirstOther;rewrite other in Second by exact SecondOther;eapply Injective;eassumption.
 - injection Run as Out Reply;subst out answer.
   assert(Lost:fst(R.tryTake V(values s)key)=false)by(rewrite Take;reflexivity).
   pose proof(K.failed V(values s)key Lost)as Equal;rewrite Take in Equal;cbn[snd]in Equal;subst next.
   change(Valid released s);exact Before.
Qed.
Theorem finished released s owner q out key:Valid released s->finish owner q s=Some(out,key)->Valid(key::released)out.
Proof.
 intros[Unique[Released[Active Injective]]]Run;unfold finish in Run.
 destruct(owners s owner)as[actual|]eqn:Owned;[|discriminate];injection Run as Out Key;subst out actual.
 destruct(Active owner key Owned)as[Old Fresh].
 assert(Frame:forall index,K.Nonfree V(values s)index->K.Nonfree V(R.publish V(values s)key q)index).
 {intros index Good;apply K.published_nonfree;exact Good. }
 split;[constructor;assumption|split;[intros index[Equal|Member];[subst index;apply Frame;exact Old|apply Frame,Released;exact Member]|split]].
 - intros worker index Held;cbn[owners]in Held;cbn[values];destruct(Nat.eq_dec worker owner)as[->|Different].
   + rewrite same in Held;discriminate.
   + rewrite other in Held by exact Different;destruct(Active worker index Held)as[Good Missing].
     split;[apply Frame;exact Good|intros[Equal|Member];[subst index;apply Different;eapply Injective;eassumption|contradiction]].
 - intros first second index First Second;cbn[owners]in First,Second.
   destruct(Nat.eq_dec first owner)as[->|FirstOther];[rewrite same in First;discriminate|].
   destruct(Nat.eq_dec second owner)as[->|SecondOther];[rewrite same in Second;discriminate|].
   rewrite other in First by exact FirstOther;rewrite other in Second by exact SecondOther;eapply Injective;eassumption.
Qed.
End Payload.
End SourceInstallClaimOwnership.
Print Assumptions SourceInstallClaimOwnership.claimed.
Print Assumptions SourceInstallClaimOwnership.finished.
