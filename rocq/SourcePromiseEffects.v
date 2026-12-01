(** Bulk and universe caches have no deferred environment reads. Their
    complete source state changes and errors are embedded unchanged. *)
From ConLeche Require Import Syntax SourceDiagnosticEffects SourcePromiseState.
Unset Implicit Arguments.
Module SourcePromiseEffects.
Module S:=SourcePromiseState.
Module D:=SourceDiagnosticEffects.
Definition bulk e vs d:=S.pure(D.bulk e vs d).
Theorem bulk_same fe e vs d:S.Same fe(bulk e vs d)(D.bulk e vs d).
Proof. apply S.pure_same. Qed.
Definition level l r:=S.pure(D.level l r).
Theorem level_same fe l r:S.Same fe(level l r)(D.level l r).
Proof. apply S.pure_same. Qed.
Definition levelList ls rs:=S.pure(D.levelList ls rs).
Theorem levelList_same fe ls rs:S.Same fe(levelList ls rs)(D.levelList ls rs).
Proof. apply S.pure_same. Qed.
Definition fueled site o:=S.pure(D.fueled site o).
Theorem fueled_same fe site o:S.Same fe(fueled site o)(D.fueled site o).
Proof. apply S.pure_same. Qed.
Definition levels lps us e:=S.pure(D.levels lps us e).
Theorem levels_same fe lps us e:S.Same fe(levels lps us e)(D.levels lps us e).
Proof. apply S.pure_same. Qed.
Definition spine args t e:=S.pure(D.spine args t e).
Theorem spine_same fe args t e:S.Same fe(spine args t e)(D.spine args t e).
Proof. apply S.pure_same. Qed.
Definition residual e args:=S.pure(D.residual e args).
Theorem residual_same fe e args:S.Same fe(residual e args)(D.residual e args).
Proof. apply S.pure_same. Qed.
End SourcePromiseEffects.
Print Assumptions SourcePromiseEffects.bulk_same.
Print Assumptions SourcePromiseEffects.levelList_same.
