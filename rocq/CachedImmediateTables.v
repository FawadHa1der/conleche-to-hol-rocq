(** Same-record table ownership for every actual immediate declaration.
    A worker's stored environment starts empty; deferred table reads in
    its index are distinct from the tables it newly installs. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockInstall SourceIndex SourcePins SourceCanon CachedState CachedDeclarationChecks
 CachedYields CachedBasisStage CachedQuotientStage CachedAxiomStage CachedReduceStage CachedNatDefinitionStage
 CachedImmediate CachedBlockTail CachedTableOrigins SourceBlockMemberSlots.
Import ListNotations.
Unset Implicit Arguments.
Module CachedImmediateTables.
Import BlockInstallation CachedState CachedDeclarationChecks CachedYields CachedTableOrigins.
Definition Same fe next:=tabs next=tabs fe.
Definition Owned next:=forall t,In t(tabs next)->In(pt_structName t)(map ci_name(consts next)).
Lemma empty_owned next:tabs next=[]->Owned next.
Proof. intros Empty t Member;rewrite Empty in Member;contradiction. Qed.
Lemma same_owned m fe:tabs fe=[]->Yields m(Same fe)->Yields m Owned.
Proof. intros Empty Same;eapply mono;[exact Same|intros next Tables];apply empty_owned;rewrite Tables;exact Empty. Qed.
Lemma basis_one fe ci:Yields(CachedBasisStage.one fe ci)(Same fe).
Proof. unfold CachedBasisStage.one;apply CachedYields.bind;intro;apply pure;reflexivity. Qed.
Lemma basis_many ds:forall fe,Yields(CachedBasisStage.many fe ds)(Same fe).
Proof.
 induction ds;intro fe;cbn[CachedBasisStage.many];[apply pure;reflexivity|].
 eapply bind_using;[apply basis_one|intros next First];eapply mono;[apply IHds|intros final Rest];unfold Same in *;congruence.
Qed.
Theorem basis fe kind:Yields(CachedBasisStage.check fe kind)(Same fe).
Proof. unfold CachedBasisStage.check;apply CachedYields.bind;intro;apply basis_many. Qed.
Theorem quotient fe kind cv:Yields(CachedQuotientStage.check fe kind cv)(Same fe).
Proof.
 unfold CachedQuotientStage.check;destruct(SourcePins.quotPinHit kind cv);[|apply failure].
 destruct kind;try(apply pure;reflexivity);apply basis.
Qed.
Theorem axiom r fe cv:Yields(CachedAxiomStage.check r fe cv)(Same fe).
Proof.
 unfold CachedAxiomStage.check;destruct(Name_eqb(cv_name cv)quotSoundName).
 - intros s next post Run;apply CachedQuotientStage.sound_success in Run as[-> _];reflexivity.
 - apply CachedYields.bind;intro;apply lift_success;intros next Run.
   unfold CachedAxiomStage.tail in Run.
   repeat match type of Run with context[if ?b then _ else _]=>destruct b end;
    try discriminate;inversion Run;reflexivity.
Qed.
Theorem native r pins fe cv value hint:Yields(CachedNatDefinitionStage.check r pins fe cv value hint)(Same fe).
Proof. unfold CachedNatDefinitionStage.check;repeat(apply CachedYields.bind;intro);apply pure;reflexivity. Qed.
Theorem reduce r fe cv value:Yields(CachedReduceStage.check r fe cv value)(Same fe).
Proof. unfold CachedReduceStage.check;repeat(apply CachedYields.bind;intro);apply pure;reflexivity. Qed.
Theorem inductive mode fuel r fe block np:tabs fe=[]->
 Yields(CachedImmediate.inductive r(CachedBlockTail.checkBlock mode fuel)fe block np)Owned.
Proof.
 intro Empty;unfold CachedImmediate.inductive;destruct(SourcePins.basisPinHit block).
 - apply same_owned with(fe:=fe);[exact Empty|apply basis].
 - apply CachedYields.bind;intro;destruct(BlockParts.InductiveBlocks.blockParts np block).
   + apply SourceBlockMemberSlots.block;exact Empty.
   + intros s next post Run;exfalso;eapply CachedImmediate.shapeless_never;exact Run.
Qed.
Theorem check mode fuel pins fe d:tabs fe=[]->
 Yields(CachedImmediate.check mode fuel pins(CachedBlockTail.checkBlock mode fuel)fe d)Owned.
Proof.
 intro Empty;destruct d;cbn[CachedImmediate.check].
 - apply same_owned with(fe:=fe);[exact Empty|apply axiom].
 - apply same_owned with(fe:=fe);[exact Empty|apply native].
 - apply failure.
 - apply same_owned with(fe:=fe);[exact Empty|apply reduce].
 - apply same_owned with(fe:=fe);[exact Empty|apply basis].
 - apply inductive;exact Empty.
 - apply same_owned with(fe:=fe);[exact Empty|apply quotient].
Qed.
Theorem step mode fuel pins fe d:tabs fe=[]->
 Yields(CachedImmediate.step mode fuel pins(CachedBlockTail.checkBlock mode fuel)fe d)Owned.
Proof. intro Empty;unfold CachedImmediate.step;apply CachedYields.bind;intro;apply check;exact Empty. Qed.
End CachedImmediateTables.
Print Assumptions CachedImmediateTables.step.
