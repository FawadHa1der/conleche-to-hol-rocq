(** Actual projection-table guards establish raw name support of every
    visible body. Table insertion preserves stored declaration syntax and
    eta links because the constant environment is unchanged. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax Semantics BlockParts BlockInstall BlockTail ResolvedReading
  SourceResolveSyntax SourceResolveStored SourceResolveMajor SourceInstalledResolution.
Import ListNotations.
Unset Implicit Arguments.
Module SourceResolutionTables.
Import BlockInstallation UniformBlockInstall.
Module B:=InductiveBlocks.
Module RS:=SourceResolveStored.
Module R:=SourceInstalledResolution.
Lemma metadata:forall env next,env_consts next=env_consts env->R.Holds env->
  RS.Stored next /\R.EtaConstructors next /\SourceResolveMajor.Installed next.
Proof.
  intros env next hc old.
  assert(lookup:ResolvedReading.LookupExt env next)by(intros n ci hf;unfold Env_find in *;rewrite hc;exact hf).
  assert(back:R.RecursorsBackOrSilent env next).
  { intros n cv mi rp rules hf;left;unfold Env_find in *;rewrite hc in hf;exact hf. }
  split.
  - unfold RS.Stored;rewrite hc;eapply Forall_impl;[|exact(R.stored env old)].
    intros ci hi;exact(RS.info_names env next(RS.same_names env next hc)ci hi).
  - split.
    + exact(R.eta_transfer env next lookup(R.eta_constructors env old)back).
    + exact(R.heads_transfer env next lookup(R.stored env old)(R.eta_constructors env old)(R.heads env old)back).
Qed.
Theorem table:forall t c lps np nf sort guards cv env next,
  checkStructProjTable t c lps np nf sort guards cv env=ret next->R.Holds env->R.Holds next.
Proof.
  intros t c lps np nf sort guards cv env next hr old;unfold checkStructProjTable in hr.
  apply bind_ok in hr as[bodies[hb hr]];apply bind_ok in hr as[[][hg hr]];
    apply bind_ok in hr as[[][hf hr]];apply bind_ok in hr as[[][hn hr]];inversion hr;subst next.
  apply guard_ok in hg as[hg _];apply andb_true_iff in hg as[hlen hguards];apply Nat.eqb_eq in hlen.
  destruct(metadata env(mkEnv(env_consts env)(mkProjTable t lps np c nf sort bodies guards::env_tables env))eq_refl old)
    as[hstored[heta hheads]].
  constructor;[exact hstored|exact heta|exact hheads|].
  intros n i entry hentry;unfold Env_findProj,Env_findTable,Env_find in hentry;
    cbn[env_consts env_tables]in hentry;fold(Env_find env n)in hentry.
  destruct(Env_find env n)as[ci|]eqn:hfind;[|discriminate].
  cbn[find_table pt_structName]in hentry;destruct(Name_eqb t n)eqn:hname.
  - cbn[pt_numFields]in hentry;destruct(i<?nf)eqn:hi;[|discriminate];inversion hentry;subst entry.
    cbn[ProjTable_entry pe_body];apply Nat.ltb_lt in hi.
    pose proof(proj1(forallb_forall _ _)hguards(nth i bodies(ESort LZero))ltac:(apply nth_In;rewrite hlen;exact hi))as hbody.
    repeat rewrite andb_true_iff in hbody;destruct hbody as[[[hfree hlevels]hresolve]hbound].
    eapply(RS.expression env);[apply RS.same_names;reflexivity|exact hresolve].
  - eapply(RS.expression env);[apply RS.same_names;reflexivity|].
    apply(R.projections env old n i entry);unfold Env_findProj,Env_findTable;rewrite hfind;exact hentry.
Qed.
Theorem batch:forall p entries env next,checkBlockTables p entries env=ret next->R.Holds env->R.Holds next.
Proof.
  intros p entries;induction entries as[|[ms[ctors sortss]]rest ih];intros env next hr old;[inversion hr;subst;exact old|].
  cbn[checkBlockTables]in hr;apply bind_ok in hr as[mid[ht hr]];apply(ih mid next hr).
  destruct ctors as[|[cv nf][|ctor more]];try solve[inversion ht;subst;exact old].
  destruct sortss as[|sorts[|row rows]];try solve[inversion ht;subst;exact old].
  destruct(B.ms_nIdx ms=?0);[eapply table;[exact ht|exact old]|inversion ht;subst;exact old].
Qed.
End SourceResolutionTables.
Print Assumptions SourceResolutionTables.batch.
