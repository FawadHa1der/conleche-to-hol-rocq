(** Uniform bound and ordinary-reading invariants from the executed field
    derivation and the actual U4 guard. This supplies the syntactic side
    of HoleFitAcc, including ignored recursive slots. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockInstall BlockPositivity OpenSyntaxFacts OpenTyping FlatPosDeriv FlatPosMono FlatPosAcc
  HoleMono HoleAcc TeleAcc BoundInvariant FieldWalkFacts FlatTeleAcc U4Slots.
Import ListNotations.
Unset Implicit Arguments.
Module ConstructorFieldInvariants.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping FlatPositivity FlatPositivityMono ConstructorFieldWalk.
Module HM := HoleMonotonicity.
Module FA := FlatPositivityAcc.
Module BI := PositivityBoundInvariant.
Module FT := FlatTelescopeAccessibility.
Module TA := TelescopeAccessibility.
Module U4 := ConstructorU4Slots.
Lemma nestOcc_abstract_false : forall e names lo hi d k,nestOcc names lo hi e=false -> nestOcc names lo hi(abstract1 e d k)=false.
Proof.
  induction e;intros names lo hi d k ho;simpl in *;try exact ho.
  - destruct(n =? d);simpl;[reflexivity|exact ho].
  - apply orb_false_iff in ho as[ha hb];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply orb_false_iff in ho as[ha hb];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply orb_false_iff in ho as[ha hb];rewrite IHe1,IHe2 by assumption;reflexivity.
  - apply orb_false_iff in ho as[hab hc];apply orb_false_iff in hab as[ha hb];rewrite IHe1,IHe2,IHe3 by assumption;reflexivity.
  - apply IHe;exact ho.
Qed.
Lemma flatD_ordinary_noocc : forall ops env ctx prog dep kb e kind nf,
  FlatD ops env ctx prog dep kb e kind nf -> kindOrdinary kind=true ->
  nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))nf=false.
Proof.
  intros ops env ctx prog dep kb e kind nf hd;induction hd;intro hk.
  - destruct(nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))e)eqn:ho;assumption.
  - simpl;rewrite H1; simpl;apply nestOcc_abstract_false;apply IHhd;exact hk.
  - destruct(kb =? 0);discriminate.
Qed.
Lemma noBVar_exists : forall e(p : nat -> nat -> Prop),(forall j,HM.NoBVar(p j)e)->HM.NoBVar(fun i=>exists j,p j i)e.
Proof.
  induction e;intros p hn;simpl in *;try exact I.
  - intros[j hj];exact(hn j hj).
  - exact(hn 0).
  - split;[apply IHe1|apply IHe2];intro j;specialize(hn j);tauto.
  - split;[apply IHe1;intro j;exact(proj1(hn j))|].
    eapply BI.noBVar_mono;[|apply IHe2 with(p:=fun j=>HM.shiftHole(p j));intro j;exact(proj2(hn j))].
    intros[|i]hi;[contradiction|destruct hi as[j hj];exists j;exact hj].
  - split;[apply IHe1;intro j;exact(proj1(hn j))|].
    eapply BI.noBVar_mono;[|apply IHe2 with(p:=fun j=>HM.shiftHole(p j));intro j;exact(proj2(hn j))].
    intros[|i]hi;[contradiction|destruct hi as[j hj];exists j;exact hj].
  - split;[apply IHe1;intro j;exact(proj1(hn j))|split;[apply IHe2;intro j;exact(proj1(proj2(hn j)))|]].
    eapply BI.noBVar_mono;[|apply IHe3 with(p:=fun j=>HM.shiftHole(p j));intro j;exact(proj2(proj2(hn j)))].
    intros[|i]hi;[contradiction|destruct hi as[j hj];exists j;exact hj].
  - apply IHe;exact hn.
Qed.
Lemma fieldsScoped_nth : forall fs dep j e,U4.FieldsScoped dep fs -> nth_error fs j=Some e -> Scoped(dep+j)e.
Proof.
  induction fs;intros dep[|j]e hs he;simpl in he;try discriminate.
  - inversion he;subst;rewrite Nat.add_0_r;exact(proj1 hs).
  - replace(dep+S j)with(S dep+j)by lia;eapply IHfs;[exact(proj2 hs)|exact he].
Qed.
Lemma readFields_nth : forall fs dep j e,nth_error fs j=Some e -> nth_error(FT.readFields dep fs)j=Some(readAt(dep+j)e).
Proof.
  induction fs;intros dep[|j]e he;simpl in *;try discriminate.
  - inversion he;subst;rewrite Nat.add_0_r;reflexivity.
  - rewrite(IHfs(S dep)j e he);f_equal;f_equal;lia.
Qed.
Lemma readFields_length : forall fs dep,length(FT.readFields dep fs)=length fs.
Proof. induction fs;intros;simpl;auto. Qed.
Definition ordOf kinds i := kindOrdinary(nth i kinds Ordinary).
Definition Ignored kinds l i := exists j,j<l /\ ordOf kinds j=false /\ i=l-1-j.
Lemma tagr_agrees : forall V np k l kinds(rho rho' : nat->V),
  TA.TAgr k(ordOf kinds)l rho rho' -> HM.AgreeOff(fun i=>HM.closedHoles(np+k+l)np(np+k)i\/Ignored kinds l i)rho rho'.
Proof.
  intros V np k l kinds rho rho' hr i hn;destruct(Nat.lt_ge_cases i l)as[hi|hi].
  - apply(proj1(hr i));[exact hi|].
    destruct(ordOf kinds(l-1-i))eqn:ho;[reflexivity|exfalso;apply hn;right;exists(l-1-i);repeat split;try lia;exact ho].
  - apply(proj2(hr i));destruct(Nat.le_gt_cases(l+k)i);[assumption|exfalso;apply hn;left;unfold HM.closedHoles;lia].
Qed.
Lemma u4_ignored : forall nds dep rest kinds n l nd,
  U4.FieldsScoped dep nds -> fvarRange rest<=dep+length nds -> length nds=n ->
  U4 kinds n(closeTelescope nds dep rest) -> nth_error nds l=Some nd ->
  HM.NoBVar(Ignored kinds l)(readAt(dep+l)nd).
Proof.
  intros nds dep rest kinds n l nd hs hr hlen hu hn;apply noBVar_exists;intro j.
  destruct(Nat.lt_ge_cases j l)as[hjl|hj];[destruct(ordOf kinds j)eqn:ho|].
  - eapply BI.noBVar_mono;[|apply U4.closeN_noFVars];intros i[hh[hk he]];congruence.
  - eapply BI.noBVar_mono;[|eapply U4.u4_normal_field_noBVar;[exact hs|exact hr|exact hjl|exact hn|]].
    + intros i[hh[hk he]];exact he.
    + apply(u4_nonordinary_unused kinds n(closeTelescope nds dep rest)hu j);[|exact ho].
      assert(l<length nds)by(apply nth_error_Some;rewrite hn;discriminate);lia.
  - eapply BI.noBVar_mono;[|apply U4.closeN_noFVars];intros i[hh _];lia.
Qed.
Section Derived.
Context {V : Type}(C : P.Ops V)(M : P.Meta V)(H : P.Laws C).
Let ST : SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval : Name->(Name->nat)->V)(env : Env)(phi : Name->nat).
Lemma fieldsD_scoped : forall ops ctx prog,WhnfTypeReading cval env phi ops ->
  forall n dep e kinds ads nds rest,FieldsD ops env ctx prog n dep e kinds ads nds rest -> Scoped dep e ->
  U4.FieldsScoped dep ads /\ U4.FieldsScoped dep nds /\ Scoped(dep+n)rest.
Proof.
  intros ops ctx prog hwh n dep e kinds ads nds rest hd;induction hd;intro hs.
  - rewrite Nat.add_0_r;simpl;auto.
  - assert(ha : Scoped dep a)by(destruct hs;unfold Scoped;simpl in *;lia).
    pose proof(FA.flatD_normal_scoped C M H cval env phi ops ctx prog hwh dep 0 a kind nf H0 ha)as hnf.
    destruct(IHhd(scoped_open_body dep a b hs))as[has[hns hrest]];simpl.
    split;[split;assumption|split;[split;assumption|]].
    replace(dep+S n)with(S dep+n)by lia;exact hrest.
Qed.
Lemma walkBounds_nth : forall nds dep w l nd,nth_error nds l=Some nd -> forall rho,
  FT.walkBounds C M H cval env phi w dep nds l rho=FA.fieldBound C M H cval env phi w(readAt(dep+l)nd)rho.
Proof.
  induction nds;intros dep w[|l]nd hn rho;simpl in *;try discriminate.
  - inversion hn;subst;rewrite Nat.add_0_r;reflexivity.
  - rewrite(IHnds(S dep)w l nd hn rho);replace(S dep+l)with(dep+S l)by lia;reflexivity.
Qed.
Lemma walkBounds_out : forall nds dep w l,length nds<=l -> forall rho,FT.walkBounds C M H cval env phi w dep nds l rho=P.empty C M.
Proof. induction nds;intros dep w[|l]hl rho;simpl in *;try reflexivity;try lia;apply IHnds;lia. Qed.
Theorem fieldsD_bound_agree : forall ops ctx,
  WhnfTypeReading cval env phi ops -> forall n e kinds ads nds rest,
  FieldsD ops env ctx [] n(hiAt ctx 0)e kinds ads nds rest -> Scoped(hiAt ctx 0)e ->
  U4 kinds n(closeTelescope nds(hiAt ctx 0)rest) -> forall w l rho rho',
  TA.TAgr(length(ctxNames ctx))(ordOf kinds)l rho rho' ->
  FT.walkBounds C M H cval env phi w(hiAt ctx 0)nds l rho=FT.walkBounds C M H cval env phi w(hiAt ctx 0)nds l rho'.
Proof.
  intros ops ctx hwh n e kinds ads nds rest hd hs hu w l rho rho' hr.
  destruct(Nat.lt_ge_cases l(length nds))as[hl|hl].
  - destruct(nth_error nds l)as[nd|]eqn:hnd;[|apply nth_error_None in hnd;lia].
    destruct(fieldsD_lengths ops env ctx [] _ _ _ _ _ _ _ hd)as[hks[has hns]].
    destruct(fieldsD_scoped ops ctx [] hwh _ _ _ _ _ _ _ hd hs)as[hads[hnds hrest]].
    destruct(nth_error ads l)as[a|]eqn:had;[|apply nth_error_None in had;lia].
    destruct(fieldsD_indexed ops env ctx [] _ _ _ _ _ _ _ hd l a had)as[kind[nf[hk[hn hdfield]]]].
    rewrite hnd in hn;inversion hn;subst nf;rewrite !walkBounds_nth with(nd:=nd)by exact hnd.
    apply(BI.flatD_bound_invariant C M H cval env phi ops ctx [] hwh _ _ _ _ _ hdfield (fieldsScoped_nth ads(hiAt ctx 0)l a hads had)(Ignored kinds l)).
    + eapply u4_ignored;[exact hnds|rewrite hns;exact(proj1 hrest)|exact hns|exact hu|exact hnd].
    + unfold hiAt;simpl;rewrite !Nat.add_0_r;apply tagr_agrees;exact hr.
  - rewrite !walkBounds_out by exact hl;reflexivity.
Qed.
Theorem fieldsD_ordinary_agree : forall ops ctx,
  WhnfTypeReading cval env phi ops -> forall n e kinds ads nds rest,
  FieldsD ops env ctx [] n(hiAt ctx 0)e kinds ads nds rest -> Scoped(hiAt ctx 0)e ->
  U4 kinds n(closeTelescope nds(hiAt ctx 0)rest) ->
  TA.OrdinaryReadings C M H cval env phi(length(ctxNames ctx))(ordOf kinds)0(FT.readFields(hiAt ctx 0)nds).
Proof.
  intros ops ctx hwh n e kinds ads nds rest hd hs hu l f hf ho rho rho' hr;simpl in ho,hr.
  destruct(fieldsD_lengths ops env ctx [] _ _ _ _ _ _ _ hd)as[hks[has hns]].
  destruct(fieldsD_scoped ops ctx [] hwh _ _ _ _ _ _ _ hd hs)as[hads[hnds hrest]].
  assert(hl : l<length nds)by(rewrite <-(readFields_length nds(hiAt ctx 0));apply nth_error_Some;rewrite hf;discriminate).
  destruct(nth_error nds l)as[nd|]eqn:hnd;[|apply nth_error_None in hnd;lia].
  pose proof(readFields_nth nds(hiAt ctx 0)l nd hnd)as he;rewrite hf in he;inversion he;subst f.
  destruct(nth_error ads l)as[a|]eqn:had;[|apply nth_error_None in had;lia].
  destruct(fieldsD_indexed ops env ctx [] _ _ _ _ _ _ _ hd l a had)as[kind[nf[hk[hn hdfield]]]].
  rewrite hnd in hn;inversion hn;subst nf.
  assert(hkind : kindOrdinary kind=true).
  { unfold ordOf in ho;rewrite(nth_error_nth kinds l Ordinary hk)in ho;exact ho. }
  apply(HM.interp_noBVar cval env phi _ (fun i=>HM.closedHoles(hiAt ctx 0+l)(ctxNumParams ctx)(hiAt ctx 0)i\/Ignored kinds l i)).
  - apply BI.noBVar_or.
    + apply HM.readAt_noBVar with(names:=ctxNames ctx);[exact(proj1(fieldsScoped_nth nds(hiAt ctx 0)l nd hnds hnd))|exact(proj2(fieldsScoped_nth nds(hiAt ctx 0)l nd hnds hnd))|].
      exact(flatD_ordinary_noocc ops env ctx [] _ _ _ _ _ hdfield hkind).
    + eapply u4_ignored;[exact hnds|rewrite hns;exact(proj1 hrest)|exact hns|exact hu|exact hnd].
  - unfold hiAt;simpl;rewrite !Nat.add_0_r;apply tagr_agrees;exact hr.
Qed.
End Derived.
End ConstructorFieldInvariants.
Print Assumptions ConstructorFieldInvariants.fieldsD_bound_agree.
Print Assumptions ConstructorFieldInvariants.fieldsD_ordinary_agree.
