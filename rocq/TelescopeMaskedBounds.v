(** Telescope bounds can depend on an arbitrary set of outer positions,
    together with the earlier ordinary fields. A finite parameter mask
    therefore avoids imposing agreement on irrelevant base-frame slots. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics TeleAcc.
Import ListNotations.
Unset Implicit Arguments.
Module TelescopeMaskedBounds.
Definition ParamPos b np i:=i<b /\ b-1-i<np.
Section Frames.
Context{V:Type}.
Definition Agree(mask:nat->Prop)(ord:nat->bool)l(rho rho':nat->V):Prop:=forall i,
  (i<l->ord(l-1-i)=true->rho i=rho' i)/\
  (l<=i->mask(i-l)->rho i=rho' i).
Lemma push_same:forall mask ord l rho rho',Agree mask ord l rho rho'->
  forall a,Agree mask ord(S l)(push a rho)(push a rho').
Proof.
  intros mask ord l rho rho' agree a[|i];cbn;[split;[reflexivity|lia]|split].
  - intros inside tag;apply(proj1(agree i));[lia|replace(l-0-S i)with(l-1-i)in tag by lia;exact tag].
  - intros outside masked;apply(proj2(agree i));[lia|exact masked].
Qed.
End Frames.
Section Bounds.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Definition Ordinary mask ord l fs:=forall i f,nth_error fs i=Some f->ord(l+i)=true->
  forall rho rho',Agree mask ord(l+i)rho rho'->
  interp cval env phi rho f=interp cval env phi rho' f.
Lemma tail:forall mask ord l f fs,Ordinary mask ord l(f::fs)->Ordinary mask ord(S l)fs.
Proof.
  intros mask ord l f fs readings i g found tag rho rho' agree.
  replace(S l+i)with(l+S i)in tag,agree by lia.
  exact(readings(S i)g found tag rho rho' agree).
Qed.
Theorem bound:forall w mask ord af,
  (forall l rho rho',Agree mask ord l rho rho'->af l rho=af l rho')->
  forall fs l,Ordinary mask ord l fs->forall rho rho',Agree mask ord l rho rho'->
  TelescopeAccessibility.teleBound C M H cval env phi w ord af l fs rho=
  TelescopeAccessibility.teleBound C M H cval env phi w ord af l fs rho'.
Proof.
  intros w mask ord af invariant fs;induction fs as[|f fs ih];intros l readings rho rho' agree;[reflexivity|].
  cbn[TelescopeAccessibility.teleBound];rewrite(invariant l rho rho' agree);f_equal.
  destruct(ord l)eqn:tag.
  - assert(equal:interp cval env phi rho f=interp cval env phi rho' f).
    { apply(readings 0 f eq_refl);rewrite Nat.add_0_r;assumption. }
    etransitivity;[exact(f_equal(fun A=>P.union C(P.image C
      (fun a=>TelescopeAccessibility.teleBound C M H cval env phi w ord af(S l)fs(push a rho))
      (TelescopeAccessibility.guardU C M w A)))equal)|].
    f_equal;apply(P.image_congr H);intros a member.
    apply ih;[eapply tail;exact readings|apply push_same;exact agree].
  - apply ih;[eapply tail;exact readings|apply push_same;exact agree].
Qed.
End Bounds.
End TelescopeMaskedBounds.
Print Assumptions TelescopeMaskedBounds.bound.
