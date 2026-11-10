(** Actual annotated source field checks construct the stronger coordinate
    support needed by stored LFP presentations. The same support preserves
    every result-index reading, without requiring the proposed index value
    to belong to its index tower. Bounds, ordinary-field agreement and
    accessibility are extracted from the executed source derivations. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple Access Syntax Denotes Semantics
  BlockInstall BlockPositivity OpenTyping FlatPosMono FlatPosAcc HoleMono HoleAcc TupleTower TeleAcc HoleFrame
  IndexedCtor IndexedCtorAccess HoleFitAcc FieldWalkFacts FlatTeleAcc NormalTeleAcc FieldInvariants CtorReturn
  FlatBlockAccess SourceFrame SourceClaims SourceFramedReading SourceFlatAccessibility SourceFieldAccessibility SourceFieldInvariants HoleCoordinateSupport.
Import ListNotations.
Unset Implicit Arguments.
Module SourceCoordinateSupport.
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
Theorem support:forall X,T.InTupleSpace C M w k indices X->forall m j fs xs,
  m<k->nth_error(fields m)j=Some fs->HM.SpineFit cval env phi(frame X)fs xs->
  exists B(g:V->nat*(V*V)),Families.Subset C B(HFA.blockBound C M H cval env phi w k u ids params fields ord af) /\
    (forall b,P.mem C b B->A.InTup C M k indices X(g b)) /\
    forall Y,T.InTupleSpace C M w k indices Y->
      (forall b,P.mem C b B->A.InTup C M k indices Y(g b))->
      HM.SpineFit cval env phi(frame Y)fs xs /\
      forall e,In e(nth j(results m)[])->
        interp cval env phi(HM.consList xs(frame X))e=interp cval env phi(HM.consList xs(frame Y))e.
Proof.
  apply(HoleCoordinateSupport.support C M H cval env phi w k u ids params fields results ord af).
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
End Derived.
End SourceCoordinateSupport.
Print Assumptions SourceCoordinateSupport.support.
