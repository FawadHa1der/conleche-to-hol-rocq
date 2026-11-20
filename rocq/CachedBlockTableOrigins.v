(** Every table returned by a complete actual general-block installation
    is old or belongs to one of that block's own type formers. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts BlockInstall SourceIndex SourceDeltaEffects SourceBlockDeltas
 CachedState CachedBlockOps CachedBlockInstall CachedBlockTail CachedYields CachedSkelFormers CachedTableOrigins.
Import ListNotations.
Unset Implicit Arguments.
Module CachedBlockTableOrigins.
Import CachedState CachedBlockOps CachedBlockTail CachedYields CachedTableOrigins.
Module B:=InductiveBlocks.
Lemma former_tables p isRec cvs i fe:tabs(CachedBlockInstall.consBlockInds p isRec cvs i fe)=tabs fe.
Proof. rewrite SourceBlockDeltas.former_delta;apply SourceDeltaEffects.all_tables. Qed.
Lemma constructor_tables np ctors fe:tabs(CachedBlockInstall.consBlockCtors np ctors fe)=tabs fe.
Proof. rewrite SourceBlockDeltas.group_delta;apply SourceDeltaEffects.all_tables. Qed.
Lemma recursor_tables cs:forall fe,tabs(pushAll cs fe)=tabs fe.
Proof. induction cs;intro fe;[reflexivity|cbn[pushAll];rewrite IHcs;reflexivity]. Qed.
Theorem pass mode fuel fe p isRec:Yields(checkBlockPass mode fuel fe p isRec)
 (fun q=>tabs(passEnv q)=tabs fe /\exists s,passShape q=B.withSort p s).
Proof.
 unfold checkBlockPass;eapply bind_using;[apply CachedSkelFormers.checked|intros[next[cvs shape]][s[Shape[Names Push]]]].
 cbn[fst snd]in *;subst shape.
 apply bind;intro;apply bind;intros[cs sorts];apply bind;intros[ctx holes];apply bind;intros[rd cls];
 apply bind;intros[kinds[nfs st]];apply bind;intro final;apply pure.
 split;[cbn[passEnv];rewrite Push;apply former_tables|exists s;reflexivity].
Qed.
Definition Origins p fe next:=forall t,In t(tabs next)->In t(tabs fe)\/In(pt_structName t)(B.memberNames p).
Theorem tail mode fuel block q:Yields(checkBlockTail mode fuel block q)(Origins(passShape q)(passEnv q)).
Proof.
 unfold checkBlockTail;apply bind;intro;apply bind;intro;apply bind;intro out.
 eapply mono.
 - apply CachedTableOrigins.members;intros[ms value]Member;cbn[fst];apply in_combine_l in Member;exact Member.
 - intros next[Consts Tables];rewrite recursor_tables,constructor_tables in Tables;exact Tables.
Qed.
Theorem block mode fuel fe raw parts:Yields(checkBlock mode fuel fe raw parts)(Origins(B.toBlockShape parts)fe).
Proof.
 unfold checkBlock;apply bind;intro;apply bind;intro.
 eapply bind_using;[apply pass|intros q[Tables[s Shape]]].
 eapply mono;[apply tail|intros next Result].
 unfold Origins in *;rewrite Tables,Shape in Result;exact Result.
Qed.
End CachedBlockTableOrigins.
Print Assumptions CachedBlockTableOrigins.block.
