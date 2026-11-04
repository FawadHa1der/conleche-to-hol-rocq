(** Accessible LFP constructors from the actual annotated source field
    checks. This closes the former global WhnfTypeReading seam: each field
    walk carries its real satisfied annotation context, and the only checker
    semantic service is the proved source reduction claim. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple Access Syntax Denotes Semantics
  BlockInstall BlockPositivity OpenTyping FlatPosMono FlatPosAcc HoleMono HoleAcc TupleTower TeleAcc HoleFrame
  IndexedCtor IndexedCtorAccess HoleFitAcc FieldWalkFacts FlatTeleAcc NormalTeleAcc FieldInvariants CtorReturn
  FlatBlockAccess SourceFrame SourceClaims SourceFramedReading SourceFlatAccessibility SourceFieldAccessibility SourceFieldInvariants.
Import ListNotations.
Unset Implicit Arguments.
Module SourceFlatBlockAccessibility.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono ConstructorFieldWalk FlatBlockAccessibility.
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
Section Derived.
Context {V : Type}(C : P.Ops V)(M : P.Meta V)(H : P.Laws C).
Let ST : SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env : Env)(model:EnvModel env)(phi : Name->nat)
  (ops : CheckerOps)(ctx : NestCtx)(w : nat)(u : nat->nat)(ids : nat->list Expr)(params : nat->V)
  (data : nat->list CtorDatum).
Local Abbreviation cval:=(em_cval model).
Local Abbreviation k := (length(ctxNames ctx)).
Local Abbreviation indices := (HF.indices C M H cval env phi u ids params).
Local Abbreviation frame := (HF.frame C M H cval env phi k u ids params).
Local Abbreviation rel := (HF.accRel C M H cval env phi w k u ids params).
Local Abbreviation q := (HF.MemberQ k ids).
Definition fields m := map(normalFields ctx)(data m).
Definition results m := map(resultIndices ctx)(data m).
Definition ord m j := FI.ordOf(datumKinds(nth j(data m)defaultDatum)).
Definition af m j := FT.walkBounds C M H cval env phi w(hiAt ctx 0)(datumNormals(nth j(data m)defaultDatum)).
Hypothesis normal:forall d e nf,opWhnf ops env d e=ret nf->SourceClaims.Red env model phi d e nf.
Hypothesis checked:forall m,m<k->forall d,In d(data m)->DatumChecked ops env ctx d.
Hypothesis annotated:forall m,m<k->forall d,In d(data m)->SourceFramedReading.On env model phi rel(hiAt ctx 0)(datumCrest d).
Lemma normal_frame:forall d e nf,SourceFrame.Frame d e->opWhnf ops env d e=ret nf->SourceFrame.Frame d nf.
Proof. intros d e nf hf hr;exact(proj1(normal d e nf hr hf)). Qed.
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
  eapply(SourceFieldAccessibility.normals C M H env model phi ops normal OccChoice ctx [] _ _ _ _ _ _ _ hdr);
    [simpl;lia|exact member_accFrame|exact(annotated m hm d hd)|apply(HF.accRel_ptFree C M H cval env phi)|exact(sized m hm d hd)].
Qed.
Theorem accepted_fields_fitAcc : IA.FitAcc C M H cval env phi w k u indices frame fields results
  (HFA.blockBound C M H cval env phi w k u ids params fields ord af).
Proof.
  apply(HFA.fields_fitAcc C M H cval env phi w k u ids params fields results ord af).
  - intros m hm j hj;unfold fields in hj;rewrite length_map in hj.
    assert(hd : In(nth j(data m)defaultDatum)(data m))by(apply nth_In;exact hj).
    destruct(checked m hm _ hd)as[hdr[hu hret]];unfold af,ord.
    exact(SourceFieldInvariants.bound_agree C M H cval env phi ops normal_frame ctx _ _ _ _ _ _ hdr(proj1(annotated m hm _ hd))hu w).
  - intros m hm j hj;unfold fields in hj;rewrite length_map in hj.
    assert(hd : In(nth j(data m)defaultDatum)(data m))by(apply nth_In;exact hj).
    destruct(checked m hm _ hd)as[hdr[hu hret]];unfold fields,ord.
    rewrite nth_indep with(d':=normalFields ctx defaultDatum)by(rewrite length_map;exact hj);rewrite map_nth.
    exact(SourceFieldInvariants.ordinary_agree C M H cval env phi ops normal_frame ctx _ _ _ _ _ _ hdr(proj1(annotated m hm _ hd))hu).
  - intros m hm j hj;unfold fields in hj;rewrite length_map in hj;unfold fields,af.
    rewrite nth_indep with(d':=normalFields ctx defaultDatum)by(rewrite length_map;exact hj);rewrite map_nth.
    apply(datum_teleAcc m hm);apply nth_In;exact hj.
  - intros m hm j hj x y hx hy xs hfit hfit' e he;unfold fields in hj;rewrite length_map in hj.
    assert(hd : In(nth j(data m)defaultDatum)(data m))by(apply nth_In;exact hj).
    destruct(checked m hm _ hd)as[hdr[hu hret]].
    pose proof(SourceFieldInvariants.fields_scoped ops env normal_frame ctx [] _ _ _ _ _ _ _ hdr(proj1(annotated m hm _ hd)))as[_[_ hrsc]].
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
Proof. exact(FlatBlockAccessibility.fieldsEq_bound C M H cval env phi w).
Qed.
Lemma accepted_fields_bound : forall x,T.InTupleSpace C M w k indices x -> forall m,m<k ->forall fs,In fs(fields m)->
  w<>0 -> TT.BoundS C M w(TT.teleOfFields C M H cval env phi(frame x)fs).
Proof.
  intros x hx m hm fs hfs hw;apply in_map_iff in hfs as[d[<- hd]].
  destruct(checked m hm d hd)as[hdr[hu hret]].
  pose proof(HF.accRel_refl C M H cval env phi w k u ids params x hx)as hr.
  eapply fieldsEq_bound;[exact(SourceFieldAccessibility.field_equal C M H env model phi ops normal ctx [] _ _ _ _ _ _ _ hdr rel(annotated m hm d hd))|exact hr|].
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
End SourceFlatBlockAccessibility.
Print Assumptions SourceFlatBlockAccessibility.accepted_fields_fitAcc.
Print Assumptions SourceFlatBlockAccessibility.accepted_constructor_mem.
