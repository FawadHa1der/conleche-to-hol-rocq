(** Accepted flat member-constructor data -> the actual accessible LFP
    operator. All accessibility, uniform-bound and return-index premises
    are discharged from executed field derivations/U4/return guards.
    Remaining caller obligations are the concrete checker's typed crest,
    field universe bound, and checked former arities. No model conclusion
    or accessibility kit is accepted. Nested auxiliary groups are separate. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple Access Syntax Denotes Semantics
  BlockInstall BlockPositivity OpenTyping FlatPosMono FlatPosAcc HoleMono HoleAcc TupleTower TeleAcc HoleFrame
  IndexedCtor IndexedCtorAccess HoleFitAcc FieldWalkFacts FlatTeleAcc NormalTeleAcc FieldInvariants CtorReturn.
Import ListNotations.
Unset Implicit Arguments.
Module FlatBlockAccessibility.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono ConstructorFieldWalk.
Module HM := HoleMonotonicity.
Module HA := HoleAccessibility.
Module FA := FlatPositivityAcc.
Module HF := MemberHoleFrames.
Module FT := FlatTelescopeAccessibility.
Module NT := NormalTelescopeAccessibility.
Module FI := ConstructorFieldInvariants.
Module CR := ConstructorReturnReading.
Module TT := TupleTowers.
Module T := Tuples.
Module A := Accessibility.
Module IC := IndexedConstructors.
Module IA := IndexedConstructorAccess.
Module HFA := HoleFitAccessibility.
Record CtorDatum := mkCtorDatum {
  datumN : nat; datumCrest : Expr; datumKinds : list NestFieldKind;
  datumInputs : list Expr; datumNormals : list Expr; datumResult : Expr
}.
Definition defaultDatum := mkCtorDatum 0(ESort LZero)[][][](ESort LZero).
Definition DatumChecked ops env ctx d :=
  FieldsD ops env ctx [](datumN d)(hiAt ctx 0)(datumCrest d)(datumKinds d)(datumInputs d)(datumNormals d)(datumResult d) /\
  U4(datumKinds d)(datumN d)(closeTelescope(datumNormals d)(hiAt ctx 0)(datumResult d)) /\
  forallb(fun e=>negb(nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx 0)e))(getAppArgs(datumResult d))=true.
Definition normalFields ctx d := FT.readFields(hiAt ctx 0)(datumNormals d).
Definition resultIndices ctx d := map(readAt(hiAt ctx 0+datumN d))(getAppArgs(datumResult d)).
Lemma nth_error_mapped : forall X Y(f:X->Y)xs j y,nth_error(map f xs)j=Some y -> exists x,nth_error xs j=Some x /\ y=f x.
Proof.
  intros X Y f xs;induction xs;intros[|j]y hy;simpl in hy;try discriminate.
  - inversion hy;exists a;auto.
  - exact(IHxs j y hy).
Qed.
Section Derived.
Context {V : Type}(C : P.Ops V)(M : P.Meta V)(H : P.Laws C).
Let ST : SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval : Name->(Name->nat)->V)(env : Env)(phi : Name->nat)
  (ops : CheckerOps)(ctx : NestCtx)(w : nat)(u : nat->nat)(ids : nat->list Expr)(params : nat->V)
  (data : nat->list CtorDatum).
Local Abbreviation k := (length(ctxNames ctx)).
Local Abbreviation indices := (HF.indices C M H cval env phi u ids params).
Local Abbreviation frame := (HF.frame C M H cval env phi k u ids params).
Local Abbreviation rel := (HF.accRel C M H cval env phi w k u ids params).
Local Abbreviation q := (HF.MemberQ k ids).
Definition fields m := map(normalFields ctx)(data m).
Definition results m := map(resultIndices ctx)(data m).
Definition ord m j := FI.ordOf(datumKinds(nth j(data m)defaultDatum)).
Definition af m j := FT.walkBounds C M H cval env phi w(hiAt ctx 0)(datumNormals(nth j(data m)defaultDatum)).
Hypothesis whnf_reading : WhnfTypeReading cval env phi ops.
Hypothesis checked : forall m,m<k -> forall d,In d(data m)->DatumChecked ops env ctx d.
Hypothesis scoped : forall m,m<k -> forall d,In d(data m)->Scoped(hiAt ctx 0)(datumCrest d).
Hypothesis graded : forall m,m<k -> forall d,In d(data m)->GradedOn cval env phi rel(hiAt ctx 0)(datumCrest d).
Hypothesis sized : forall m,m<k -> forall d,In d(data m)->
  FT.FieldsBoundOn C M H cval env phi w rel(FT.readFields(hiAt ctx 0)(datumInputs d)).
Hypothesis former_arity : forall m name,nth_error(ctxNames ctx)m=Some name ->
  nestArity ctx name-length(ctxParams ctx)=length(ids m).
Lemma member_accFrame : FA.AccHoleFrame ctx [](hiAt ctx 0)q rel.
Proof.
  split.
  - intros rho rho' hr i hi;pose proof(HF.accRel_tagr C M H cval env phi w k u ids params rho rho' hr(fun _=>true)i)as hh.
    apply(proj2 hh);simpl;destruct(Nat.le_gt_cases k i);[assumption|exfalso;apply hi;unfold HM.closedHoles,hiAt;simpl;rewrite !Nat.add_0_r;lia].
  - intros i h hh;unfold nestHoleAt in hh;destruct(ctxNumParams ctx <=? i)eqn:hi;[apply Nat.leb_le in hi|discriminate].
    simpl in hh;rewrite app_nil_r in hh;unfold rootHoles in hh.
    apply nth_error_mapped in hh as[name[hn he]];subst h.
    exists(i-ctxNumParams ctx);split.
    + apply nth_error_Some;rewrite hn;discriminate.
    + split;[unfold hiAt;simpl;lia|simpl;apply former_arity;exact hn].
Qed.
Context(OccChoice : P.Meta(V -> @HA.Occ V)).
Lemma datum_teleAcc : forall m,m<k -> forall d,In d(data m)->
  TelescopeAccessibility.TeleAccP C M H cval env phi w(FT.walkBounds C M H cval env phi w(hiAt ctx 0)(datumNormals d))0 q rel(normalFields ctx d).
Proof.
  intros m hm d hd;destruct(checked m hm d hd)as[hdr[hu hret]].
  eapply(NT.fieldsD_normal_accessible C M H cval env phi OccChoice ops ctx [] whnf_reading _ _ _ _ _ _ _ hdr);
    [simpl;lia|exact(scoped m hm d hd)|exact member_accFrame|exact(graded m hm d hd)|apply(HF.accRel_ptFree C M H cval env phi)|exact(sized m hm d hd)].
Qed.
Theorem accepted_fields_fitAcc : IA.FitAcc C M H cval env phi w k u indices frame fields results
  (HFA.blockBound C M H cval env phi w k u ids params fields ord af).
Proof.
  apply(HFA.fields_fitAcc C M H cval env phi w k u ids params fields results ord af).
  - intros m hm j hj;unfold fields in hj;rewrite length_map in hj.
    assert(hd : In(nth j(data m)defaultDatum)(data m))by(apply nth_In;exact hj).
    destruct(checked m hm _ hd)as[hdr[hu hret]];unfold af,ord.
    exact(FI.fieldsD_bound_agree C M H cval env phi ops ctx whnf_reading _ _ _ _ _ _ hdr(scoped m hm _ hd)hu w).
  - intros m hm j hj;unfold fields in hj;rewrite length_map in hj.
    assert(hd : In(nth j(data m)defaultDatum)(data m))by(apply nth_In;exact hj).
    destruct(checked m hm _ hd)as[hdr[hu hret]];unfold fields,ord.
    rewrite nth_indep with(d':=normalFields ctx defaultDatum)by(rewrite length_map;exact hj);rewrite map_nth.
    exact(FI.fieldsD_ordinary_agree C M H cval env phi ops ctx whnf_reading _ _ _ _ _ _ hdr(scoped m hm _ hd)hu).
  - intros m hm j hj;unfold fields in hj;rewrite length_map in hj;unfold fields,af.
    rewrite nth_indep with(d':=normalFields ctx defaultDatum)by(rewrite length_map;exact hj);rewrite map_nth.
    apply(datum_teleAcc m hm);apply nth_In;exact hj.
  - intros m hm j hj x y hx hy xs hfit hfit' e he;unfold fields in hj;rewrite length_map in hj.
    assert(hd : In(nth j(data m)defaultDatum)(data m))by(apply nth_In;exact hj).
    destruct(checked m hm _ hd)as[hdr[hu hret]].
    pose proof(FI.fieldsD_scoped C M H cval env phi ops ctx [] whnf_reading _ _ _ _ _ _ _ hdr(scoped m hm _ hd))as[_[_ hrsc]].
    pose proof(fieldsD_lengths ops env ctx [] _ _ _ _ _ _ _ hdr)as[_[_ hlen]].
    unfold results in he;rewrite nth_indep with(d':=resultIndices ctx defaultDatum)in he by(rewrite length_map;exact hj);rewrite map_nth in he.
    apply in_map_iff in he as[a[<- ha]].
    eapply(CR.return_guard_agree C M H cval env phi ctx _ _ hrsc hret);[|exact ha].
    pose proof(CR.spineFit_length V ST cval env phi _ _ _ hfit)as hxs.
    unfold fields in hxs;rewrite nth_indep with(d':=normalFields ctx defaultDatum)in hxs by(rewrite length_map;exact hj);rewrite map_nth in hxs.
    unfold normalFields in hxs;rewrite FI.readFields_length,hlen in hxs;exact hxs.
Qed.
Lemma fieldsEq_bound : forall fs gs r,NT.FieldsEqOn C M H cval env phi r fs gs -> forall rho,r rho rho ->
  TT.BoundS C M w(TT.teleOfFields C M H cval env phi rho fs)->TT.BoundS C M w(TT.teleOfFields C M H cval env phi rho gs).
Proof.
  induction fs as[|f fs ih];intros[|g gs]r he rho hr hb;simpl in he;try contradiction;[exact I|].
  destruct he as[he hrest];pose proof(proj1(he rho rho hr))as heq.
  change(interp cval env phi rho f=interp cval env phi rho g)in heq.
  cbn[TT.teleOfFields TT.BoundS]in hb|-*;split.
  - unfold ST in heq;rewrite <-heq;exact(proj1 hb).
  - intros x hx;assert(hxf : P.mem C x(interp cval env phi rho f))by(rewrite heq;exact hx).
    apply(ih gs _ hrest(push x rho));[exists x,rho,rho;repeat split;auto|exact(proj2 hb x hxf)].
Qed.
Lemma accepted_fields_bound : forall x,T.InTupleSpace C M w k indices x -> forall m,m<k ->forall fs,In fs(fields m)->
  w<>0 -> TT.BoundS C M w(TT.teleOfFields C M H cval env phi(frame x)fs).
Proof.
  intros x hx m hm fs hfs hw;apply in_map_iff in hfs as[d[<- hd]].
  destruct(checked m hm d hd)as[hdr[hu hret]].
  pose proof(HF.accRel_refl C M H cval env phi w k u ids params x hx)as hr.
  eapply fieldsEq_bound;[exact(NT.fieldsD_reading C M H cval env phi ops ctx [] whnf_reading _ _ _ _ _ _ _ hdr(scoped m hm d hd)rel(graded m hm d hd))|exact hr|].
  exact(sized m hm d hd(frame x)(frame x)hr hw).
Qed.
Context(TupleExt : forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(A.BT V)).
Theorem accepted_operator_closed : exists l,T.IsClosedTuple C M w k indices(IC.operator C M H cval env phi w u indices frame fields results)l.
Proof.
  apply(IA.fitAcc_closed C M H cval env phi w k u indices frame fields results TupleExt TreeMeta(HFA.blockBound C M H cval env phi w k u ids params fields ord af));
    [apply(HFA.blockBound_small C M H cval env phi)|exact accepted_fields_fitAcc|exact accepted_fields_bound].
Qed.
Theorem accepted_constructor_mem : forall m idx j fs xs,m<k ->P.mem C idx(indices m)->
  IA.FitsAt C M H cval env phi u frame fields results(IC.carrier C M H cval env phi w k u indices frame fields results)m idx j fs xs ->
  P.mem C(IC.injection C M w j xs)(P.app C M(IC.carrier C M H cval env phi w k u indices frame fields results m)idx).
Proof.
  apply(IA.constructor_mem_accessible_carrier C M H cval env phi w k u indices frame fields results TupleExt TreeMeta(HFA.blockBound C M H cval env phi w k u ids params fields ord af));
    [apply(HFA.blockBound_small C M H cval env phi)|exact accepted_fields_fitAcc|exact accepted_fields_bound].
Qed.
End Derived.
End FlatBlockAccessibility.
Print Assumptions FlatBlockAccessibility.accepted_fields_fitAcc.
Print Assumptions FlatBlockAccessibility.accepted_constructor_mem.
