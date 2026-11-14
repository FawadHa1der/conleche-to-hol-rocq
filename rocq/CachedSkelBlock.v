(** Complete cached general-block skeleton, including the actual
    positivity pass, generated recursors and projection-table tail. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall SourceIndex SourceInstallSkel SourceSkelPush
 CachedState CachedBlockOps CachedBlockInstall CachedBlockTail CachedYields CachedSkelFormers CachedSkelConstructors CachedSkelRecursors.
Import ListNotations.
Unset Implicit Arguments.
Module CachedSkelBlock.
Import CachedState CachedBlockOps CachedBlockTail CachedYields SourceInstallSkel.
Module B:=InductiveBlocks.
Lemma table t c lps np nf sort guards cv fe:Yields(checkStructProjTable t c lps np nf sort guards cv fe)
 (fun next=>SourceSkelPush.skels next=SourceSkelPush.skels fe).
Proof. unfold checkStructProjTable;repeat(apply bind;intro);apply pure;reflexivity. Qed.
Theorem tables p entries:forall fe,Yields(checkBlockTables p entries fe)
 (fun next=>SourceSkelPush.skels next=SourceSkelPush.skels fe).
Proof.
 induction entries as[|[ms[cs us]]entries IH];intro fe;cbn[checkBlockTables].
 - apply pure;reflexivity.
 - eapply bind_using with(P:=fun next=>SourceSkelPush.skels next=SourceSkelPush.skels fe).
   + destruct cs as[|[cv nf][|extra cs]],us as[|sorts[|extraU us]];try(apply pure;reflexivity).
     destruct(B.ms_nIdx ms =? 0);[apply table|apply pure;reflexivity].
   + intros next Same;eapply mono;[apply IH|intros final Rest];congruence.
Qed.
Lemma zipped members:forall(cvs:list ConstantVal),length cvs=length members->
 map(fun entry=>B.ms_ctors(fst entry))(combine members cvs)=map B.ms_ctors members.
Proof.
 induction members;intros[|cv cvs]Length;try reflexivity;try(cbn[length]in Length;lia).
 cbn[combine map fst];f_equal;apply IHmembers;cbn[length]in Length;lia.
Qed.
Definition PassSpec fe p(q:Pass):=
 SourceSkelPush.skels(passEnv q)=blockIndSkels(B.bs_members p)(SourceSkelPush.skels fe) /\
 exists s,passShape q=B.withSort p s /\ passCtors q=map B.ms_ctors(B.bs_members p).
Theorem pass mode fuel fe p isRec:Yields(checkBlockPass mode fuel fe p isRec)(PassSpec fe p).
Proof.
 unfold checkBlockPass.
 eapply bind_using;[apply CachedSkelFormers.skeleton|intros[next[cvs shape]][Skels[s[Shape Length]]]].
 cbn[fst snd]in *;subst shape.
 apply bind;intro.
 eapply bind_using;[apply CachedSkelConstructors.groups|intros[cs sorts]Ctors].
 apply bind;intros[ctx holes];apply bind;intros[rd cls];apply bind;intros[kinds[nfs st]];apply bind;intro final.
 apply pure;split;[exact Skels|exists s;split;[reflexivity|]].
 cbn[fst]in Ctors;rewrite Ctors;apply zipped;exact Length.
Qed.
Theorem tail mode fuel block q sk:
 SourceSkelPush.skels(passEnv q)=blockIndSkels(B.bs_members(passShape q))sk->
 passCtors q=map B.ms_ctors(B.bs_members(passShape q))->
 Yields(checkBlockTail mode fuel block q)(fun next=>SourceSkelPush.skels next=shapeSkels(passShape q)sk).
Proof.
 intros Formers Ctors;unfold checkBlockTail.
 apply bind;intro;apply bind;intro.
 eapply bind_using;[apply CachedSkelRecursors.generated|intros recs Names].
 eapply mono;[apply tables|intros next Tables].
 rewrite Tables,(CachedSkelRecursors.pushes _ _ _ _ _ _ Names),Ctors,CachedSkelConstructors.group_push,Formers.
 reflexivity.
Qed.
Theorem check mode fuel fe block parts:Yields(checkBlock mode fuel fe block parts)
 (fun next=>SourceSkelPush.skels next=blockSkels parts(SourceSkelPush.skels fe)).
Proof.
 unfold checkBlock;apply bind;intro;apply bind;intro.
 eapply bind_using;[apply pass|intros q[Skels[s[Shape Ctors]]]].
 eapply mono.
 - apply tail with(sk:=SourceSkelPush.skels fe);rewrite Shape;assumption.
 - intros next Result;rewrite Shape,shape_sort in Result;exact Result.
Qed.
End CachedSkelBlock.
Print Assumptions CachedSkelBlock.check.
