(** Extract the actual retained flat constructor data from the source
    installation pass. Uniformity, absolute field checks and both name
    uniqueness conditions are recovered from their executed guards. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck BlockTail
  FormerCheckFacts FormerLookupFacts BlockHoleFacts ConstructorGroupFacts CtorWalkFacts CtorDataExtraction FlatBlockAccess.
Import ListNotations.
Unset Implicit Arguments.
Module SourceFlatPassWitness.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Module B:=InductiveBlocks.
Record Facts ops env rawp q ctx holes outs dss:Prop:={
  formers:checkBlockInds ops env rawp(B.blockRawRec rawp)=ret(passEnv q,(passFormers q,passShape q));
  groups:checkBlockCtors ops(passEnv q)(passEnv q)(passShape q)(combine(B.bs_members(passShape q))(passFormers q))=
    ret(passCtors q,passSorts q);
  context:blockNestCtx(passShape q)(passFormers q)(Env_find(passEnv q))=ret(ctx,holes);
  alignment:ConstructorDataExtraction.ListTriple
    (ConstructorDataExtraction.ListTriple(ConstructorDataExtraction.DatumMatches ops(passEnv q)ctx holes))(passCtors q)outs dss;
  absolute:checkAbsCtorSortsAll ops(passEnv q)ctx(passCtors q)outs=ret tt
}.
Theorem extract:forall ops env rawp q,checkBlockPass ops env rawp(B.blockRawRec rawp)=ret q->nestKindsFlat(passKinds q)=true->
  exists ctx holes outs dss,Facts ops env rawp q ctx holes outs dss.
Proof.
  intros ops env rawp q hr hflat;unfold checkBlockPass in hr.
  apply bind_ok in hr as[[env1[cvs p]][hi hr]];apply bind_ok in hr as[[ctors sorts][hg hr]];
    apply bind_ok in hr as[[ctx holes][hc hr]];apply bind_ok in hr as[[read classes][hclasses hr]];
    apply bind_ok in hr as[[kinds[nfs st]][hp hr]];apply bind_ok in hr as[st'[hseeds hr]].
  inversion hr;subst q;cbn[passKinds]in hflat.
  destruct(ConstructorWalkFacts.checkBlockPositivity_run _ _ _ _ _ _ _ _ _ hp)
    as[ctx'[holes'[outs[hctx[hu[hroot[ha[hk hn]]]]]]]].
  rewrite hc in hctx;inversion hctx;subst ctx' holes';rewrite hk in hflat.
  destruct(ConstructorDataExtraction.nestRoot_flat_data ops env1 ctx holes ctors emptyState outs st hroot
    (ConstructorDataExtraction.kindsFlat_outputs outs hflat))as[dss hd].
  exists ctx,holes,outs,dss;constructor;assumption.
Qed.
Lemma combine_rows:forall ms cvs,length ms=length cvs->
  map(fun q: B.MemberShape*ConstantVal=>B.ms_ctors(fst q))(combine ms cvs)=map B.ms_ctors ms.
Proof.
  induction ms;intros[|cv cvs]hlen;cbn[length]in hlen;try discriminate;[reflexivity|].
  cbn[combine map];rewrite IHms by lia;reflexivity.
Qed.
Section Names.
Variables(ops:CheckerOps)(env:Env)(rawp:B.BlockShape)(q:BlockPass)(ctx:NestCtx)(holes:list Expr)
  (outs:list(list(list NestFieldKind*Expr)))(dss:list(list FlatBlockAccessibility.CtorDatum)).
Hypothesis facts:Facts ops env rawp q ctx holes outs dss.
Theorem same_members:B.bs_members(passShape q)=B.bs_members rawp.
Proof. exact(proj1(proj2(FormerCheckFacts.checkBlockInds_items _ _ _ _ _ _ _ (formers _ _ _ _ _ _ _ _ facts)))). Qed.
Theorem context_names:ctxNames ctx=B.memberNames rawp.
Proof.
  rewrite(proj1(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _(context _ _ _ _ _ _ _ _ facts))).
  unfold B.memberNames;rewrite same_members;reflexivity.
Qed.
Theorem same_constructors:concat(passCtors q)=B.allCtors rawp.
Proof.
  rewrite(proj1(ConstructorGroupFacts.checkBlockCtors_items _ _ _ _ _ _ _(groups _ _ _ _ _ _ _ _ facts))).
  rewrite combine_rows.
  - unfold B.allCtors;rewrite same_members;reflexivity.
  - pose proof(f_equal (@length Name)(proj1(FormerCheckFacts.checkBlockInds_items _ _ _ _ _ _ _ (formers _ _ _ _ _ _ _ _ facts))))as hn.
    unfold B.memberNames in hn;rewrite !length_map in hn;rewrite same_members;lia.
Qed.
Theorem names_unique:Name_nodup(B.memberNames rawp)=true->NoDup(ctxNames ctx).
Proof. intro hn;rewrite context_names;apply FormerCheckFacts.name_nodup_true;exact hn. Qed.
Theorem constructors_unique:Name_nodup(map(fun ca=>cv_name(fst ca))(B.allCtors rawp))=true->
  Name_nodup(map(fun ca=>cv_name(fst ca))(concat(passCtors q)))=true.
Proof. rewrite same_constructors;exact(fun h=>h). Qed.
Theorem np:ctxNumParams ctx=B.bs_nP(passShape q).
Proof. exact(proj1(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _(context _ _ _ _ _ _ _ _ facts))))). Qed.
End Names.
End SourceFlatPassWitness.
Print Assumptions SourceFlatPassWitness.extract.
