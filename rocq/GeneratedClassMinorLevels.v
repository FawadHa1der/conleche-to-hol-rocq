(** The concrete generated motive bound and minor step respect universe
    assignments pointwise. Their slot values and finite call rows stay
    fixed; only checked stored arities and expression readings vary. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockRecursor HoleMono HoleFrame TaggedSum TupleTower
  StoredLfpDatum StoredLevelSyntax SourceTargetClasses SourceCanonicalClasses SourceClassPoint
  SourceClassLevelReading GeneratedClassMinor GeneratedCallLevelReading GeneratedCallData.
Unset Implicit Arguments.
Module GeneratedClassMinorLevels.
Section Levels.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(own:StoredLfpDatum.Data V)(blocks:list(StoredLfpDatum.Data V))
  (cval:Name->(Name->nat)->V)(env:Env)(p:InductiveBlocks.BlockShape)(rows:list SourceTargetClasses.Row)
  (g:BlockRecursors.ClassGen)(rd:BlockRecursors.ClassRead)(base:nat->V).
Hypothesis values:forall n phi psi,(forall k,phi k=psi k)->cval n phi=cval n psi.
Hypothesis syntax:forall c,StoredLevelSyntax.Holds(SourceCanonicalClasses.datum own blocks env rows c).
Variables(phi psi:Name->nat).
Hypothesis equal:forall n,phi n=psi n.
Lemma arity:forall c,GeneratedClassMinor.arity own blocks env p rows phi c=
  GeneratedClassMinor.arity own blocks env p rows psi c.
Proof.
  intro c;unfold GeneratedClassMinor.arity.
  rewrite(StoredLevelSyntax.index_fields _ _ _(syntax c _ _
    (SourceClassLevelReading.levels env rows phi psi equal c)));reflexivity.
Qed.
Theorem bound:forall xs z,GeneratedClassMinor.boundAt C M H own blocks env p rows g rd phi xs z=
  GeneratedClassMinor.boundAt C M H own blocks env p rows g rd psi xs z.
Proof.
  intros xs z;unfold GeneratedClassMinor.boundAt.
  destruct(P.decide M(exists i,P.sfst C M z=TaggedSums.O.vnat C M i))as[[i tag]|absent].
  - rewrite tag,!(TaggedSums.natFibre_vnat C M H);unfold GeneratedClassMinor.motive;rewrite arity;reflexivity.
  - rewrite !(TaggedSums.natFibre_of_not C M)by exact absent;reflexivity.
Qed.
Lemma points:forall c xs,SourceClassPoint.point C M own blocks env p rows phi c xs=
  SourceClassPoint.point C M own blocks env p rows psi c xs.
Proof. intros;apply SourceClassLevelReading.point;[exact equal|apply syntax]. Qed.
Theorem hypothesis:forall q xs fs F,
  GeneratedClassMinor.hypothesis C M H own blocks cval env p rows phi base q xs fs F=
  GeneratedClassMinor.hypothesis C M H own blocks cval env p rows psi base q xs fs F.
Proof.
  intros q xs fs F;unfold GeneratedClassMinor.hypothesis.
  apply(GeneratedCallLevelReading.hole C M H cval env phi psi values equal).
  intros args fit;rewrite(GeneratedCallLevelReading.target C M H cval env phi psi
    (SourceClassPoint.point C M own blocks env p rows phi)(SourceClassPoint.point C M own blocks env p rows psi)
    base values equal points q xs fs args);reflexivity.
Qed.
Theorem step:forall xs e F,
  GeneratedClassMinor.stepAt C M H own blocks cval env p rows g rd phi base xs e F=
  GeneratedClassMinor.stepAt C M H own blocks cval env p rows g rd psi base xs e F.
Proof.
  intros xs e F;unfold GeneratedClassMinor.stepAt,GeneratedClassMinor.hypotheses.
  apply f_equal;apply f_equal;apply map_ext;intro q;apply hypothesis.
Qed.
End Levels.
End GeneratedClassMinorLevels.
Print Assumptions GeneratedClassMinorLevels.bound.
Print Assumptions GeneratedClassMinorLevels.step.
