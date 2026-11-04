(** Eager memo transactions preserve the complete caller invariant and
    reproduce the actual eager pure slot, with no shared fuel requirement. *)
From ConLeche Require Import Syntax BlockInstall CoreReduction CoreDefEq CoreKnot SourceFrame
  CachedState CachedInvariant CachedFramedCalls.
Unset Implicit Arguments.
Module CachedEagerSimulation.
Import BlockInstallation SourceFrame CachedState CachedInvariant.
Lemma pure_slot:forall fuel mode env d a b,
  CoreReduction.defeq(CoreKnot.pureKnot(CoreDefEq.toEager mode)fuel)env d a b=
  CoreReduction.defeqE(CoreKnot.pureKnot mode fuel)env d a b.
Proof. intros[];reflexivity. Qed.
Theorem transaction:forall mode env f,
  CachedFramedCalls.Binary(CoreDefEq.toEager mode)env false f ->
  CachedFramedCalls.Binary mode env true(fun d a b=>withEagerMemos(CoreDefEq.eager mode)(f d a b)).
Proof.
  intros mode env f body s d a b hs ha hb v out hr;unfold withEagerMemos in hr.
  pose proof(enter mode env s hs)as hstart.
  destruct(enterEager(CoreDefEq.eager mode)s)as[saved start]eqn:hen;cbn[snd]in hstart.
  apply bind_ok in hr as[[w post][hbody hr]];cbn[fst snd]in hr;inversion hr;subst w out.
  destruct(body start d a b hstart ha hb v post hbody)as[hp[fuel hf]].
  split.
  - pose proof(leave mode env s post hs hp)as hl;rewrite hen in hl;exact hl.
  - exists fuel;rewrite <-pure_slot;exact hf.
Qed.
End CachedEagerSimulation.
Print Assumptions CachedEagerSimulation.transaction.
