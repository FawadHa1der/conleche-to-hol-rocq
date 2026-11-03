(** Closed computation certificates for the exact pinned quotient signatures. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BasisSyntax Frontend KernelMonotone.
Import ListNotations.
Module QuotSignatures.
Module B := BasisSyntax.
Definition mkBase := mkEnv [B.quotRaw] (env_tables Env_empty).
Definition liftBase := mkEnv [B.quotRaw;eqCI] (env_tables Env_empty).
Definition indBase := mkEnv [B.quotMkRaw;B.quotRaw] (env_tables Env_empty).
Definition soundBase := mkEnv [B.quotMkRaw;B.quotRaw;eqCI] (env_tables Env_empty).
Lemma quot_signature_checked : checkClosedType 60 Env_empty (cv_type (toConstantVal B.quotRaw)) = true.
Proof. vm_compute; reflexivity. Qed.
Lemma mk_signature_checked : checkClosedType 60 mkBase (cv_type (toConstantVal B.quotMkRaw)) = true.
Proof. vm_compute; reflexivity. Qed.
Lemma lift_signature_checked : checkClosedType 100 liftBase (cv_type (toConstantVal B.quotLiftRaw)) = true.
Proof. vm_compute; reflexivity. Qed.
Lemma ind_signature_checked : checkClosedType 100 indBase (cv_type (toConstantVal B.quotIndRaw)) = true.
Proof. vm_compute; reflexivity. Qed.
Lemma sound_signature_checked : checkClosedType 100 soundBase (cv_type (toConstantVal B.quotSoundRaw)) = true.
Proof. vm_compute; reflexivity. Qed.
End QuotSignatures.
