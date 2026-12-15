(** The live EREC prefix survives all of promote_new, including the
    recursive traversals of installed constants and projection tables. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat.
From ConLeche Require Import AguaL AguaLErecAllocMeaning AguaLEnvRec AguaLEnvRecReadback
  AguaLEnvPromoteKeep AguaLEnvPromoteFlow AguaLEnvPromoteRecords AguaCheckerSourceProgram.
Import ListNotations AguaL AguaLErecAllocMeaning AguaLEnvRec AguaLEnvRecReadback
  AguaLEnvPromoteKeep AguaLEnvPromoteFlow AguaLEnvPromoteRecords.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLEnvPromoteNew.

Definition driver name := existsb (String.eqb name)
  ["promote_new";"promote_new_consts";"promote_new_tables";
   "promote_ci_list";"promote_ci";"promote_proj_tables"].

Definition record_call name n :=
  stable name ||
  (Nat.eqb n 2 && (String.eqb name "promote_proj_table" ||
    (String.eqb name "pci_plain" || (String.eqb name "pci_ctor" ||
    (String.eqb name "pci_defn" || (String.eqb name "pci_ind" || String.eqb name "pci_rec")))))).

Lemma driver_check : check driver record_call AguaCheckerSourceProgram = true.
Proof. vm_compute; reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram exec invoke.

Lemma record_handles fuel : Handles AguaCheckerSourceProgram fuel record_call.
Proof.
  intros old name args s values t Accept Prior Run.
  apply orb_true_iff in Accept as [Stable|RecordCall].
  - exact (preserved _ _ _ _ _ _ _ Stable Prior Run).
  - apply andb_true_iff in RecordCall as [Size Case].
    destruct args as [|f [|p [|x xs]]]; try discriminate Size.
    apply orb_true_iff in Case as [Table|Case].
    + apply String.eqb_eq in Table. subst name. exact (promote_proj_table _ _ _ _ _ _ _ Prior Run).
    + apply orb_true_iff in Case as [Plain|Case].
      * apply String.eqb_eq in Plain. subst name. exact (pci_plain _ _ _ _ _ _ _ Prior Run).
      * apply orb_true_iff in Case as [Ctor|Case].
        -- apply String.eqb_eq in Ctor. subst name. exact (pci_ctor _ _ _ _ _ _ _ Prior Run).
        -- apply orb_true_iff in Case as [Defn|Case].
           ++ apply String.eqb_eq in Defn. subst name. exact (pci_defn _ _ _ _ _ _ _ Prior Run).
           ++ apply orb_true_iff in Case as [Ind|Rec].
              ** apply String.eqb_eq in Ind. subst name. exact (pci_ind _ _ _ _ _ _ _ Prior Run).
              ** apply String.eqb_eq in Rec. subst name. exact (pci_rec _ _ _ _ _ _ _ Prior Run).
Qed.

Theorem promote_new fuel count tables vis fresh s values t :
  PoolSmall (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "promote_new" [count;tables;vis;fresh] s = Ok (values,t) ->
  ArrExt (active (heap s)) (active (heap t)).
Proof.
  intros Small Run.
  assert (Prior : Keep (active (heap s)) (heap s)).
  { split; [exact Small|]. intros i v At. exact At. }
  exact (proj2 (walks _ _ _ driver_check record_handles _
    fuel "promote_new" _ s values t eq_refl Prior Run)).
Qed.

End AguaLEnvPromoteNew.
Print Assumptions AguaLEnvPromoteNew.promote_new.
