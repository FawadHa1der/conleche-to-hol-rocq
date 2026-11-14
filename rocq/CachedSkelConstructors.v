(** Actual constructor checking returns the original constructor headers
    and field counts, including after every cached core guard. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts BlockInstall SourceIndex SourceInstallSkel SourceSkelPush
 CachedState CachedBlockOps CachedBlockInstall CachedYields.
Import ListNotations.
Unset Implicit Arguments.
Module CachedSkelConstructors.
Import CachedState CachedBlockOps CachedBlockInstall CachedYields SourceInstallSkel.
Module B:=InductiveBlocks.
Lemma one ops fe0 fe t lps np ni sort prop large cv nf former:
 Yields(checkSumCtor ops fe0 fe t lps np ni sort prop large cv nf former)(fun q=>fst q=cv).
Proof.
 unfold checkSumCtor;repeat(apply bind;intro);apply pure;reflexivity.
Qed.
Lemma sum ops fe0 fe t lps np ni sort prop large former cs:
 Yields(checkSumCtors ops fe0 fe t lps np ni sort prop large former cs)(fun q=>fst q=cs).
Proof.
 induction cs as[|[cv nf]cs IH];cbn[checkSumCtors].
 - apply pure;reflexivity.
 - eapply bind_using;[apply one|intros q Head].
   eapply bind_using;[exact IH|intros qs Tail];apply pure;cbn[fst];rewrite Head,Tail;reflexivity.
Qed.
Theorem groups ops fe0 fe p members:Yields(checkBlockCtors ops fe0 fe p members)
 (fun q=>fst q=map(fun entry=>B.ms_ctors(fst entry))members).
Proof.
 induction members as[|[ms cv]members IH];cbn[checkBlockCtors].
 - apply pure;reflexivity.
 - eapply bind_using;[apply sum|intros q Head].
   eapply bind_using;[exact IH|intros qs Tail];apply pure;cbn[map fst];rewrite Head,Tail;reflexivity.
Qed.
Lemma sum_push np cs:forall fe,
 SourceSkelPush.skels(consSumCtors np cs fe)=sumCtorSkels np(map(fun c=>(cv_name(fst c),snd c))cs)(SourceSkelPush.skels fe).
Proof.
 induction cs as[|[cv nf]cs IH];intro fe;[reflexivity|].
 cbn[consSumCtors map sumCtorSkels fold_left fst snd];rewrite IH;reflexivity.
Qed.
Theorem group_push np members:forall fe,
 SourceSkelPush.skels(consBlockCtors np(map B.ms_ctors members)fe)=blockCtorSkels np members(SourceSkelPush.skels fe).
Proof.
 induction members;intro fe;[reflexivity|].
 cbn[map consBlockCtors blockCtorSkels];rewrite IHmembers,sum_push;reflexivity.
Qed.
End CachedSkelConstructors.
Print Assumptions CachedSkelConstructors.groups.
Print Assumptions CachedSkelConstructors.group_push.
