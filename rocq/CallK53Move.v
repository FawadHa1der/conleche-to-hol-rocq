(** Move the accepted K53 field telescope to a later generator depth.
    Its parameter range guards keep the operational class-match inputs
    exactly fixed, so no inference or definitional-equality run is replayed. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  ClassFieldFacts ClassComparisonRun CtorCheckFacts CallSubstitutionSyntax CallDepthMove.
Import ListNotations.
Unset Implicit Arguments.
Module CallK53Move.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck CallSubstitutionSyntax.
Lemma level_refl:forall xs,InductiveBlocks.levelListEq xs xs=true.
Proof. induction xs;[reflexivity|cbn[InductiveBlocks.levelListEq];rewrite Level_eqb_refl,IHxs;reflexivity]. Qed.
Lemma expr_refl:forall e,exprEq e e=true.
Proof.
  induction e;cbn[exprEq];try(rewrite ?Nat.eqb_refl,?Name_eqb_refl,?Level_eqb_refl,?level_refl,?IHe,?IHe1,?IHe2,?IHe3;reflexivity).
  destruct l;cbn[exprEq];[apply Nat.eqb_refl|apply list_nat_eqb_refl].
Qed.
Lemma list_refl:forall xs,exprListEq xs xs=true.
Proof. induction xs;[reflexivity|cbn[exprListEq];rewrite expr_refl,IHxs;reflexivity]. Qed.
Lemma erased_map:forall xs cut dst,map eraseFVarTys(map(CallDepthMove.move cut dst)xs)=
  map(CallDepthMove.move cut dst)(map eraseFVarTys xs).
Proof. induction xs;intros;[reflexivity|cbn[map];rewrite CallDepthMove.erasure,IHxs;reflexivity]. Qed.
Lemma comparison:forall xs ys,exprListEq(map eraseFVarTys xs)(map eraseFVarTys ys)=true->forall cut dst,
  exprListEq(map eraseFVarTys(map(CallDepthMove.move cut dst)xs))
    (map eraseFVarTys(map(CallDepthMove.move cut dst)ys))=true.
Proof. intros xs ys same cut dst;apply ConstructorCheckFacts.exprListEq_sound in same;rewrite !erased_map,same;apply list_refl. Qed.
Lemma params_scope:forall ops env p tys pfvs us ds lvls es,
  targetClassMatch ops env p tys pfvs us ds lvls es=ret true->Forall(fun e=>fvarRange e<=length pfvs)es.
Proof.
  intros ops env p tys pfvs us ds lvls es run;pose proof(ClassComparisonRun.class_pairs _ _ _ _ _ _ _ _ _ run)as pairs.
  clear run;induction pairs;[constructor|constructor;[exact(proj1(proj2(proj2(proj2 H))))|exact IHpairs]].
Qed.
Lemma map_self:forall xs cut dst,Forall(fun e=>fvarRange e<=cut)xs->map(CallDepthMove.move cut dst)xs=xs.
Proof. intros xs cut dst scope;induction scope;[reflexivity|cbn[map];rewrite CallDepthMove.self by exact H;rewrite IHscope;reflexivity]. Qed.
Theorem checked:forall ops env p tys mc tele major field,
  targetK53 ops env p tys mc tele major field=ret true->forall cut dst,length(majorOpeners mc)<=cut->
  targetK53 ops env p tys mc(map(CallDepthMove.move cut dst)tele)
    (CallDepthMove.move cut dst major)(CallDepthMove.move cut dst field)=ret true.
Proof.
  intros ops env p tys mc tele major field accepted cut dst lower.
  destruct(ClassFieldFacts.targetK53_parts _ _ _ _ _ _ _ _ accepted)
    as[tele'[raw[n[us[lvls[strip[head[majorhead[domains[arity[indices[occurs matched]]]]]]]]]]]].
  assert(prefix:map(CallDepthMove.move cut dst)(firstn(majorNumParams mc)(getAppArgs raw))=
    firstn(majorNumParams mc)(getAppArgs raw)).
  { apply map_self;pose proof(params_scope _ _ _ _ _ _ _ _ _ matched)as scoped.
    apply Forall_forall;intros e inside;exact(Nat.le_trans _ _ _ (proj1(Forall_forall _ _)scoped e inside)lower). }
  unfold targetK53;rewrite length_map,(CallDepthMove.strips _ _ _ _ strip),comparison by exact domains.
  cbn[negb];rewrite !CallDepthMove.head,head,majorhead;cbn[CallDepthMove.move].
  rewrite !CallDepthMove.args,!length_map,!skipn_map,!firstn_map,prefix,Name_eqb_refl,arity,Nat.eqb_refl.
  rewrite comparison by exact indices;rewrite occurs;cbn[andb];exact matched.
Qed.
End CallK53Move.
Print Assumptions CallK53Move.checked.
