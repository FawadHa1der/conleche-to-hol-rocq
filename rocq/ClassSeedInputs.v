(** All seed-input side conditions are derived from the actual class
    validator and the canonical block images. No seed validity kit is
    supplied by the semantic model. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  SourceFrame ReplacementSpines BlockLookupCongruence ClassParameterFrames ClassMajorFrames
  ClassSeedFrames ClassSeedLeaves NestedSeedDerivation.
Import ListNotations.
Unset Implicit Arguments.
Module ClassSeedInputs.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck SourceFrame.
Lemma absent:forall names n,InductiveBlocks.findNameIdx names n=None->Name_mem n names=false.
Proof.
  induction names as[|head names ih];intros n found;[reflexivity|].
  cbn[InductiveBlocks.findNameIdx Name_mem]in *;destruct(Name_eqb head n)eqn:equal;[discriminate|].
  destruct(InductiveBlocks.findNameIdx names n)eqn:tail;[discriminate|].
  rewrite(ih n tail);apply orb_false_iff;split;[|reflexivity].
  apply Name_eqb_neq;intro same;subst n;rewrite Name_eqb_refl in equal;discriminate.
Qed.
Definition Outside env p m:=majorMember m=None->
  Name_mem(majorInd m)(InductiveBlocks.memberNames p)=false /\majorInd m<>quotName /\
  length(majorArgs m)=majorNumParams m /\targetCtorsOf env(majorInd m)=Some(majorNumParams m,majorCtors m).
Theorem target:forall env p ctors pfvs fvs ty m,
  targetMajorOf env p ctors pfvs fvs ty=ret m->Outside env p m.
Proof.
  intros env p ctors pfvs fvs ty m run none;unfold targetMajorOf in run;destruct(getAppFn ty);try discriminate.
  destruct(InductiveBlocks.findNameIdx(InductiveBlocks.memberNames p)n)eqn:member.
  - repeat match type of run with bind _ _=ret _=>let v:=fresh "v" in let h:=fresh "h" in apply bind_ok in run as[v[h run]]end.
    inversion run;subst m;discriminate.
  - apply bind_ok in run as[[][nonquot run]];apply guard_ok in nonquot as[nonquot _];apply negb_true_iff in nonquot.
    apply bind_ok in run as[[np cs][container run]];apply unwrap_ok in container.
    apply bind_ok in run as[[][bounded run]];apply guard_ok in bounded as[bounded _];apply andb_true_iff in bounded as[count bounds].
    apply Nat.eqb_eq in count;cbn[fst snd]in count.
    apply bind_ok in run as[[][occurs run]];apply bind_ok in run as[[ni s][instantiated run]].
    apply bind_ok in run as[ok[compared run]];apply bind_ok in run as[[][accepted run]];inversion run;subst m.
    cbn[majorInd majorArgs majorNumParams majorCtors fst snd];split;[exact(absent _ _ member)|split].
    + intro equal;subst n;rewrite Name_eqb_refl in nonquot;discriminate.
    + split;[exact count|exact container].
Qed.
Theorem keys:forall inputs np params outputs,Forall(Frame np)params->length params=np->
  resultMapM(classKeyOf np params)inputs=ret outputs->Forall(fun k=>Forall(Frame np)(classArgs k))outputs.
Proof.
  induction inputs as[|k inputs ih];intros np params outputs framed count run;cbn[resultMapM]in run.
  - inversion run;constructor.
  - apply bind_ok in run as[key[head run]];apply bind_ok in run as[rest[tail run]];inversion run;subst outputs.
    constructor;[exact(ClassParameterFrames.key np params k key framed count head)|exact(ih np params rest framed count tail)].
Qed.
Theorem majors:forall keys ops env p ctors params ms,
  Forall(Frame(InductiveBlocks.bs_nP p))params->
  Forall(fun k=>Forall(Frame(InductiveBlocks.bs_nP p))(classArgs k))keys->
  classMajors ops env p ctors params keys=ret ms->
  Forall(fun m=>Forall(Frame(InductiveBlocks.bs_nP p))(majorArgs m)/\Outside env p m)ms.
Proof.
  intro input_keys;induction input_keys as[|key rest_keys ih];intros ops env p ctors params ms framed inputs run;cbn[classMajors]in run.
  - inversion run;constructor.
  - inversion inputs as[|? ? key_frames rest_frames];subst.
    apply bind_ok in run as[m[head run]];apply bind_ok in run as[[][pins run]];
      apply bind_ok in run as[rest[tail run]];inversion run;subst ms;constructor.
    + split;[|exact(target _ _ _ _ _ _ _ head)].
      apply(ClassMajorFrames.arguments env p ctors params params(mkAppN(EConst(classInd key)(classLevels key))(classArgs key))m framed);[|exact head].
      rewrite ReplacementSpines.getAppArgs_apps;exact key_frames.
    + exact(ih ops env p ctors params rest framed rest_frames tail).
Qed.
Theorem checked:forall ops env p params ctors rd ms,Forall(Frame(InductiveBlocks.bs_nP p))params->
  length params=InductiveBlocks.bs_nP p->checkBlockClasses ops env p params ctors=ret(rd,ms)->
  Forall(fun m=>Forall(Frame(InductiveBlocks.bs_nP p))(majorArgs m)/\Outside env p m)ms.
Proof.
  intros ops env p params ctors rd ms framed count run;unfold checkBlockClasses in run.
  apply bind_ok in run as[reading[read_run run]];apply bind_ok in run as[keys'[keys_run run]];
    apply bind_ok in run as[majors'[majors_run run]];apply bind_ok in run as[[][coverage run]];inversion run;subst majors'.
  exact(majors keys' ops env p ctors params ms framed(keys _ _ _ _ framed count keys_run)majors_run).
Qed.
Section Seeds.
Variables(env:Env)(p:InductiveBlocks.BlockShape)(ctx:NestCtx)(holes:list Expr).
Hypothesis lookup:forall n,ctxFind ctx n=Env_find env n.
Hypothesis names:ctxNames ctx=InductiveBlocks.memberNames p.
Hypothesis params:ctxNumParams ctx=InductiveBlocks.bs_nP p.
Hypothesis param_count:length(ctxParams ctx)=ctxNumParams ctx.
Hypothesis hole_count:length(ctxNames ctx)=length holes.
Hypothesis holes_run:nestHoles ctx=Some holes.
Hypothesis images:Forall(Frame(hiAt ctx 0))(ctxParams ctx++holes).
Theorem seed:forall m,Outside env p m->Forall(Frame(InductiveBlocks.bs_nP p))(majorArgs m)->majorMember m=None->
  NestedSeedDerivation.Input ctx(fst(nestSeedOf ctx holes(majorInd m)(majorLevels m)(majorArgs m)(majorNumParams m)))
    (snd(nestSeedOf ctx holes(majorInd m)(majorLevels m)(majorArgs m)(majorNumParams m))).
Proof.
  intros m outside framed none;destruct(outside none)as[external[nonquot[count container]]].
  assert(frames:Forall(Frame(ctxNumParams ctx))(majorArgs m))by(rewrite params;exact framed).
  unfold NestedSeedDerivation.Input;cbn[nestSeedOf fst snd keyName keyArgs].
  rewrite length_map;split;[symmetry;exact count|split;[rewrite names;exact external|split;[exact nonquot|split]]].
  - exists(majorCtors m);rewrite count.
    pose proof(BlockLookupCongruence.container ctx(mkNestCtx[][]0[][]LZero(Env_find env))lookup(majorInd m))as same.
    change(nestContainer ctx(majorInd m)=targetCtorsOf env(majorInd m))in same.
    exact(eq_trans same container).
  - split.
    + exact(ClassSeedFrames.seed ctx holes(hiAt ctx 0)(majorInd m)(majorLevels m)(majorArgs m)(majorNumParams m)
        param_count hole_count images frames).
    + exact(ClassSeedLeaves.seed ctx holes(majorInd m)(majorLevels m)(majorArgs m)(majorNumParams m)
        param_count hole_count holes_run frames).
Qed.
Theorem classes:forall ms,Forall(fun m=>Forall(Frame(InductiveBlocks.bs_nP p))(majorArgs m)/\Outside env p m)ms->
  Forall(fun q=>NestedSeedDerivation.Input ctx(fst q)(snd q))(classSeeds ctx holes ms).
Proof.
  induction ms as[|m ms ih];intro inputs;[constructor|].
  inversion inputs as[|? ?[framed outside]rest];subst;unfold classSeeds;cbn[filterMap];destruct(majorMember m)eqn:member.
  - exact(ih rest).
  - constructor;[exact(seed m outside framed member)|exact(ih rest)].
Qed.
End Seeds.
End ClassSeedInputs.
Print Assumptions ClassSeedInputs.classes.
