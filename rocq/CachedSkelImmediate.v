(** Every accepting immediate record installs its declaration skeleton,
    including all pinned bases, quotient records and general blocks. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax BlockParts BlockInstall SourceIndex SourceInstallSkel SourceSkelPush
 SourcePins CachedState CachedDeclarationChecks CachedYields CachedBasisStage CachedQuotientStage
 CachedAxiomPins CachedAxiomStage CachedReduceStage CachedNatDefinitionStage CachedImmediate CachedBlockTail CachedSkelBlock.
Import ListNotations.
Unset Implicit Arguments.
Module CachedSkelImmediate.
Import BlockInstallation CachedState CachedDeclarationChecks CachedYields SourceInstallSkel.
Module B:=InductiveBlocks.
Lemma basis_one fe ci:Yields(CachedBasisStage.one fe ci)
 (fun next=>SourceSkelPush.skels next=ciSkel ci::SourceSkelPush.skels fe).
Proof. unfold CachedBasisStage.one;apply CachedYields.bind;intro;apply pure;reflexivity. Qed.
Lemma basis_many ds:forall fe,Yields(CachedBasisStage.many fe ds)
 (fun next=>SourceSkelPush.skels next=fold_left(fun acc ci=>ciSkel ci::acc)ds(SourceSkelPush.skels fe)).
Proof.
 induction ds;intro fe;cbn[CachedBasisStage.many].
 - apply pure;reflexivity.
 - eapply bind_using;[apply basis_one|intros next Head].
   eapply mono;[apply IHds|intros final Tail];rewrite Tail,Head;reflexivity.
Qed.
Theorem basis fe kind:Yields(CachedBasisStage.check fe kind)
 (fun next=>SourceSkelPush.skels next=basisSkels kind(SourceSkelPush.skels fe)).
Proof. unfold CachedBasisStage.check;apply CachedYields.bind;intro;apply basis_many. Qed.
Theorem quotient fe kind cv:Yields(CachedQuotientStage.check fe kind cv)
 (fun next=>SourceSkelPush.skels next=declCSkels(DeclQuot kind cv)(SourceSkelPush.skels fe)).
Proof.
 unfold CachedQuotientStage.check;destruct(SourcePins.quotPinHit kind cv);[|apply failure].
 destruct kind;try(apply pure;reflexivity);apply basis.
Qed.
Lemma tolerated fe cv:cv_name cv=sorryAxName->CachedAxiomStage.tail fe cv=ret fe.
Proof. intro Name;unfold CachedAxiomStage.tail,CachedAxiomPins.standard;rewrite Name;reflexivity. Qed.
Lemma axiom_tail fe cv:Name_eqb(cv_name cv)sorryAxName=false->
 forall next,CachedAxiomStage.tail fe cv=ret next->SourceSkelPush.skels next=Ax(cv_name cv)::SourceSkelPush.skels fe.
Proof.
 intros NotSorry next H;unfold CachedAxiomStage.tail in H;rewrite NotSorry in H.
 repeat match type of H with context[if ?b then _ else _]=>destruct b end;
 try discriminate;inversion H;reflexivity.
Qed.
Theorem axiom r fe cv:Yields(CachedAxiomStage.check r fe cv)
 (fun next=>SourceSkelPush.skels next=declCSkels(DeclAxiom cv)(SourceSkelPush.skels fe)).
Proof.
 unfold CachedAxiomStage.check;destruct(Name_eqb(cv_name cv)quotSoundName)eqn:Quot.
 - intros s next post Run;apply CachedQuotientStage.sound_success in Run as[-> _].
   cbn[declCSkels];rewrite Quot,orb_true_r;reflexivity.
 - apply CachedYields.bind;intro;apply lift_success;intros next Run.
   cbn[declCSkels];rewrite Quot,orb_false_r.
   destruct(Name_eqb(cv_name cv)sorryAxName)eqn:Sorry.
   + apply Name_eqb_eq in Sorry;rewrite(tolerated fe cv Sorry)in Run;inversion Run;reflexivity.
   + apply axiom_tail;assumption.
Qed.
Theorem native r pins fe cv value hint:Yields(CachedNatDefinitionStage.check r pins fe cv value hint)
 (fun next=>SourceSkelPush.skels next=Defn(cv_name cv)::SourceSkelPush.skels fe).
Proof. unfold CachedNatDefinitionStage.check;repeat(apply CachedYields.bind;intro);apply pure;reflexivity. Qed.
Theorem reduce r fe cv value:Yields(CachedReduceStage.check r fe cv value)
 (fun next=>SourceSkelPush.skels next=Ax(cv_name cv)::SourceSkelPush.skels fe).
Proof. unfold CachedReduceStage.check;repeat(apply CachedYields.bind;intro);apply pure;reflexivity. Qed.
Theorem inductive mode fuel r fe block np:
 Yields(CachedImmediate.inductive r(CachedBlockTail.checkBlock mode fuel)fe block np)
 (fun next=>SourceSkelPush.skels next=declCSkels(DeclInd block np)(SourceSkelPush.skels fe)).
Proof.
 unfold CachedImmediate.inductive;cbn[declCSkels];destruct(SourcePins.basisPinHit block);[apply basis|].
 apply CachedYields.bind;intro;unfold indDeclSkels;destruct(B.blockParts np block).
 - apply CachedSkelBlock.check.
 - intros s next post Run;exfalso;eapply CachedImmediate.shapeless_never;exact Run.
Qed.
Theorem check mode fuel pins fe d:
 Yields(CachedImmediate.check mode fuel pins(CachedBlockTail.checkBlock mode fuel)fe d)
 (fun next=>SourceSkelPush.skels next=declCSkels d(SourceSkelPush.skels fe)).
Proof.
 destruct d;cbn[CachedImmediate.check];[apply axiom|apply native|apply failure|apply reduce|apply basis|apply inductive|apply quotient].
Qed.
Theorem step mode fuel pins fe d:
 Yields(CachedImmediate.step mode fuel pins(CachedBlockTail.checkBlock mode fuel)fe d)
 (fun next=>SourceSkelPush.skels next=declCSkels d(SourceSkelPush.skels fe)).
Proof. unfold CachedImmediate.step;apply CachedYields.bind;intro;apply check. Qed.
End CachedSkelImmediate.
Print Assumptions CachedSkelImmediate.step.
