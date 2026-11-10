(** Accepted K metadata determines the actual graph decoder. The singleton
    and zero-field shape is derived from checkBlockInds/checkBlockCtors and
    retained positivity data. This works at Prop and requires no injection
    uniqueness or runtime constructor certificates for the K shortcut. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockParts BlockInstall BlockPositivity
  OpenTyping FlatPosMono HoleMono HoleAcc HoleFrame Access FlatTeleAcc FlatBlockAccess FlatRecursor
  IndexedCtor ConstructorDecoding TaggedSum TupleTower UnionRec.
From ConLeche Require Import SourceClaims SourceFramedReading SourceFlatRecursor SourceNullaryDecode KFieldShape CtorDataExtraction.
Import ListNotations.
Unset Implicit Arguments.
Module AcceptedKDecoder.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono.
Section Decoding.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx)
  (w:nat)(u:nat->nat)(ids:nat->list Expr)(params:nat->V)(dss:list(list FlatBlockAccessibility.CtorDatum)).
Local Abbreviation data:=(fun m=>nth m dss []).
Local Abbreviation cval:=(em_cval model).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation indices:=(MemberHoleFrames.indices C M H cval env phi u ids params).
Local Abbreviation frame:=(MemberHoleFrames.frame C M H cval env phi k u ids params).
Local Abbreviation rel:=(MemberHoleFrames.accRel C M H cval env phi w k u ids params).
Local Abbreviation fields:=(FlatBlockAccessibility.fields ctx data).
Local Abbreviation results:=(FlatBlockAccessibility.results ctx data).
Local Abbreviation carrier:=(IndexedConstructors.carrier C M H cval env phi w k u indices frame fields results).
Hypothesis normal:forall dep e nf,opWhnf ops env dep e=ret nf->SourceClaims.Red env model phi dep e nf.
Hypothesis checked:forall m,m<k->forall d,In d(data m)->FlatBlockAccessibility.DatumChecked ops env ctx d.
Hypothesis annotated:forall m,m<k->forall d,In d(data m)->SourceFramedReading.On env model phi rel(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Hypothesis sized:forall m,m<k->forall d,In d(data m)->FlatTelescopeAccessibility.FieldsBoundOn C M H cval env phi w rel
  (FlatTelescopeAccessibility.readFields(hiAt ctx 0)(FlatBlockAccessibility.datumInputs d)).
Hypothesis arity:forall m name,nth_error(ctxNames ctx)m=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids m).
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
  (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Variables(env0:Env)(rawp p:InductiveBlocks.BlockShape)(isRec:bool)(cvs:list ConstantVal)(holes:list Expr)
  (ctors:list(list(ConstantVal*nat)))(outs:list(list(list NestFieldKind*Expr)))(sorts:list(list(list Level))).
Hypothesis accepted:checkBlockInds ops env0 rawp isRec=ret(env,(cvs,p)).
Hypothesis context_run:blockNestCtx p cvs(Env_find env)=ret(ctx,holes).
Hypothesis groups:checkBlockCtors ops env env p(combine(InductiveBlocks.bs_members p)cvs)=ret(ctors,sorts).
Hypothesis alignment:ConstructorDataExtraction.ListTriple
  (ConstructorDataExtraction.ListTriple(ConstructorDataExtraction.DatumMatches ops env ctx holes))ctors outs dss.
Theorem decode:forall m idx x,m<k->idx ∈ˢ indices m->
  caps_ruleK(InductiveBlocks.blockCapsAt p m isRec)=true->x ∈ˢ P.app C M(carrier m)idx->
  ConstructorDecoding.Dec C M H cval env phi w k u indices frame fields results
    (UnionRecursion.tagged C M m idx x)(m,(0,[])).
Proof.
  intros m idx x hm hi hk hx.
  pose proof(KFieldShape.fields ops env0 env rawp p isRec cvs ctx holes ctors outs dss sorts
    accepted context_run groups alignment m hm hk)as hf.
  apply(SourceNullaryDecode.nullary C M H env model phi ops ctx w u ids params data
    normal checked annotated sized arity OccChoice TupleExt TreeMeta m idx x hm hi).
  - rewrite hf;reflexivity.
  - rewrite hf;reflexivity.
  - exact hx.
Qed.
Theorem fields_fit:forall m idx x,m<k->idx ∈ˢ indices m->
  caps_ruleK(InductiveBlocks.blockCapsAt p m isRec)=true->x ∈ˢ P.app C M(carrier m)idx->
  ConstructorDecoding.Fit C M H cval env phi u frame fields results carrier m idx 0[] /\
  x=IndexedConstructors.injection C M w 0[].
Proof.
  intros m idx x hm hi hk hx;destruct(decode m idx x hm hi hk hx)as[hm'[idx'[hi'[hfit he]]]].
  cbn[fst snd]in hfit,he;apply(UnionRecursion.tagged_inj C M H)in he as[hmm[hii hx']];subst idx'.
  split;assumption.
Qed.
End Decoding.
End AcceptedKDecoder.
Print Assumptions AcceptedKDecoder.decode.
Print Assumptions AcceptedKDecoder.fields_fit.
