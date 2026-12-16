(** Ordinary generation drivers and their eight workspace writers.
    The edge check includes the loops in class_fields_agree and
    class_nodes_agree. The writes below these loops are in callees. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord
  AguaLPendingEnvPush AguaLPendingBasisWidth AguaCheckerSourceProgram
  AguaLPendingIwPrefix AguaLPendingIwPlan AguaLPendingIwRecPlan.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Import AguaLPendingIwPrefix AguaLPendingIwRecPlan.
Module AguaLPendingIwRecCalls.

Definition driver name := existsb (String.eqb name)
  (match String.length name with
   | 10%nat => ["erase_each";"target_k53"]
   | 12%nat => ["target_holes"]
   | 13%nat => ["class_ctor_of"]
   | 14%nat => ["target_ctor_at"]
   | 15%nat => ["class_fields_of";"class_former_ty";"target_k53_args";"target_k53_tele"]
   | 16%nat => ["target_k53_heads";"target_major_nfs"]
   | 17%nat => ["class_nodes_agree";"class_stream_recs"]
   | 18%nat => ["class_fields_agree";"class_gen_ih_parts";"class_gen_minor_ty";"target_class_match"]
   | 19%nat => ["class_gen_motive_ty";"target_pi_doms_with"]
   | 20%nat => ["target_params_def_eq"]
   | 22%nat => ["class_gen_minor_ty_ih1"]
   | 23%nat => ["class_gen_minor_ty_body"]
   | 24%nat => ["class_gen_minor_ty_close";"class_gen_minor_ty_concl";"class_gen_prefix_binders"]
   | 25%nat => ["class_gen_minor_ty_concl2";"class_gen_minor_ty_ihs_go";"target_params_def_eq_step"]
   | 27%nat => ["class_gen_minor_ty_ih1_tail"]
   | 28%nat => ["class_gen_minor_ty_ih1_close"]
   | 33%nat => ["class_gen_prefix_binders_slots_go"]
   | 35%nat => ["class_gen_prefix_binders_slot_minor"]
   | 36%nat => ["class_gen_prefix_binders_slot_motive"]
   | _ => [] end).

Definition writers := [
  ("class_ctor_of_nfs",3%nat);
  ("class_ctors_of",10%nat);
  ("class_fields_of_go",7%nat);
  ("classes_ctors",7%nat);
  ("classes_nfs",8%nat);
  ("erase_fvar_tys",1%nat);
  ("gen_rec_check_former_tys",2%nat);
  ("gen_rec_check_former_tys_c",5%nat)].
Definition writer name n := existsb
  (fun e => String.eqb name (fst e) && Nat.eqb n (snd e)) writers.
Definition allowed name n := driver name || (writer name n || AguaLPendingIwPlan.allowed name n).
Definition Ready := Below allowed.

Lemma checked : check allowed driver AguaCheckerSourceProgram = true.
Proof. vm_compute. reflexivity. Qed.

Lemma earlier k : Ready (Datatypes.S k) -> Ready k.
Proof. exact (lower allowed k). Qed.

Lemma use_call fuel k name args m vs t :
  Ready fuel -> (k < fuel)%nat ->
  run AguaCheckerSourceProgram k name args m = Ok (vs,t) ->
  allowed name (List.length args) = true -> Grows m t.
Proof. exact (called allowed _ _ _ _ _ _ _). Qed.

Lemma address limit dest i n :
  limit <= U dest -> U dest + U n < wordModulus -> U i < U n ->
  limit <= U (add dest i).
Proof.
  intros First Room BelowEnd. pose proof (U_range dest). pose proof (U_range i).
  rewrite add_unsigned,Z.mod_small by lia. lia.
Qed.

End AguaLPendingIwRecCalls.
Print Assumptions AguaLPendingIwRecCalls.checked
  AguaLPendingIwRecCalls.use_call
  AguaLPendingIwRecCalls.address.
