(** Exact source substitutions used by a nested container frame. Universe
    instantiation commutes with placeholder opening and matching. An
    unreplaced member spine retains its head, which is needed to use the
    accepted canonical no-occurrence guard at different universes. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax LevelCompare BlockInstall BlockPositivity.
Import ListNotations.
Unset Implicit Arguments.
Module NestedSubstitutionSyntax.
Import BlockInstallation BlockPositivity.
Lemma levels_open:forall e ks us v d,
  instantiateLevels ks us(instantiate1 e v d)=
  instantiate1(instantiateLevels ks us e)(instantiateLevels ks us v)d.
Proof.
  induction e;intros ks us v d;cbn[instantiateLevels instantiate1];try reflexivity.
  - destruct(n =? d);[reflexivity|destruct(d <? n);reflexivity].
  - rewrite IHe1,IHe2;reflexivity.
  - rewrite IHe1,IHe2;reflexivity.
  - rewrite IHe1,IHe2;reflexivity.
  - rewrite IHe1,IHe2,IHe3;reflexivity.
  - rewrite IHe;reflexivity.
Qed.
Theorem levels_telescope:forall args e tail,instPisWith args e=Some tail->forall ks us,
  instPisWith(map(instantiateLevels ks us)args)(instantiateLevels ks us e)=
    Some(instantiateLevels ks us tail).
Proof.
  induction args as[|a args IH];intros e tail run ks us.
  - inversion run;reflexivity.
  - destruct e;cbn[instPisWith]in run;try discriminate.
    cbn[map instantiateLevels instPisWith];rewrite <-levels_open;apply IH;exact run.
Qed.
Lemma levels_placeholders:forall ks us n,
  map(instantiateLevels ks us)(nestPhs n)=nestPhs n.
Proof. intros;unfold nestPhs;rewrite map_map;reflexivity. Qed.
Theorem levels_canonical_open:forall n e tail,instPisWith(nestPhs n)e=Some tail->forall ks us,
  instPisWith(nestPhs n)(instantiateLevels ks us e)=Some(instantiateLevels ks us tail).
Proof. intros;rewrite <-(levels_placeholders ks us n);apply levels_telescope;assumption. Qed.
Lemma ph_zero:forall b e c us,phApp b e 0=Some(c,us)->e=EConst c us.
Proof. intros b e c us run;destruct e;cbn[phApp]in run;try discriminate;[inversion run;reflexivity|destruct e2;discriminate]. Qed.
Lemma ph_succ:forall b k e c us,phApp b e(S k)=Some(c,us)->
  exists f ty,e=EApp f(EFVar(b+k)ty)/\phApp b f k=Some(c,us).
Proof.
  intros b k e c us run;destruct e;cbn[phApp]in run;try discriminate.
  destruct e2;try discriminate;destruct(n =? b+k)eqn:equal;try discriminate.
  apply Nat.eqb_eq in equal;subst; eauto.
Qed.
Lemma ph_short:forall b k e c us,phApp b e k=Some(c,us)->forall m,k<m->phApp b e m=None.
Proof.
  intros b[|k]e c us run[|m]bound;try lia.
  - rewrite(ph_zero b e c us run);reflexivity.
  - destruct(ph_succ b k e c us run)as[f[ty[-> next]]];cbn[phApp].
    destruct(b+k =? b+m)eqn:equal;[apply Nat.eqb_eq in equal;lia|reflexivity].
Qed.
Theorem unreplaced_head:forall f b n names lo hi c us,
  Name_mem c names=true->forall k e,phApp b e k=Some(c,us)->k<=n->
  (k<n\/appHole f b n e=None)->nestOcc names lo hi(replaceApps f b n e)=true.
Proof.
  intros f b n names lo hi c us member k;induction k as[|k IH];intros e run bound missing.
  - pose proof(ph_zero b e c us run)as shape;subst e.
    assert(none:appHole f b n(EConst c us)=None).
    { destruct missing as[short|none];[unfold appHole;rewrite(ph_short b 0(EConst c us)c us run n short);reflexivity|exact none]. }
    cbn[replaceApps];rewrite none;exact member.
  - destruct(ph_succ b k e c us run)as[a[ty[shape next]]];subst e.
    assert(none:appHole f b n(EApp a(EFVar(b+k)ty))=None).
    { destruct missing as[short|none];[unfold appHole;rewrite(ph_short b(S k)(EApp a(EFVar(b+k)ty))c us run n short);reflexivity|exact none]. }
    cbn[replaceApps];rewrite none;cbn[nestOcc];rewrite(IH a next ltac:(lia)ltac:(left;lia));reflexivity.
Qed.
Theorem levels_ph:forall ks us b n e,
  phApp b(instantiateLevels ks us e)n=
  option_map(fun p=>(fst p,map(UniverseCompare.subst ks us)(snd p)))(phApp b e n).
Proof.
  intros ks us b n;induction n as[|n IH];intro e;destruct e;cbn[instantiateLevels phApp];try reflexivity.
  - destruct e2;reflexivity.
  - destruct e2;cbn[instantiateLevels phApp];try reflexivity.
    destruct(n0 =? b+n);[apply IH|reflexivity].
Qed.
End NestedSubstitutionSyntax.
Print Assumptions NestedSubstitutionSyntax.unreplaced_head.
Print Assumptions NestedSubstitutionSyntax.levels_canonical_open.
