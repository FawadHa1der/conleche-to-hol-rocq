(** Each actual exact-table loop step follows the proved word-level probe. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSlots AguaLArenaProbe
  AguaLArenaFindCode AguaLArenaFindLoad AguaLArenaFindAdvance AguaLArenaFindStep.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSlots AguaLArenaProbe
  AguaLArenaFindCode AguaLArenaFindLoad AguaLArenaFindAdvance AguaLArenaFindStep.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaFindModel.
Definition exactProbeAt sa s := probe (words (heap s) (tierA sa (locals s 0))) (fun _=>true) true
  (locals s 7) (locals s 6) (locals s 2) (locals s 8) (locals s 3) (locals s 4).
Lemma find_probe_read sa s raw :
  getZ (words (heap s) (tierA sa (locals s 0))) (U (loadAddress s))=Some raw ->
  probeValue (words (heap s) (tierA sa (locals s 0))) (locals s 6) (locals s 8) (locals s 3)=slotDecode raw (locals s 6).
Proof. intro Read; unfold probeValue,getD; unfold loadAddress in Read; rewrite Read; reflexivity. Qed.
Lemma find_probe_key sa s key :
  getZ (words (heap s) (tierA sa (locals s 0))) (U (add (loadAddress s) (W 1)))=Some key ->
  probeKey (words (heap s) (tierA sa (locals s 0))) (locals s 8) (locals s 3)=key.
Proof. intro Read; unfold probeKey,getD; unfold loadAddress in Read; rewrite Read; reflexivity. Qed.
Lemma slot_decode_free raw base : U raw<=U base -> slotDecode raw base=W 0.
Proof. intro Bound; unfold slotDecode; rewrite (proj2 (Z.leb_le _ _) Bound); reflexivity. Qed.
Lemma slot_decode_live raw base : U base<U raw -> slotDecode raw base=sub raw base /\ sub raw base<>W 0.
Proof.
  intro Bound; split; [unfold slotDecode; rewrite (proj2 (Z.leb_gt _ _) Bound); reflexivity|].
  intro Eq; apply (f_equal U) in Eq; rewrite sub_unsigned,zero_unsigned,Z.mod_small in Eq;
    pose proof (U_range raw); pose proof (U_range base); lia.
Qed.
Theorem exact_step_model p k sa s r t : step p k (exactFindStep sa) s=Ok (r,t) ->
  U (locals s 4)<U (locals s 2) -> heap t=heap s /\
  ((exists values,r=Returned values /\ exactProbeAt sa s=values) \/
   (r=Normal /\ exactProbeAt sa s=exactProbeAt sa t)).
Proof.
  intros Run Less; destruct (exact_step_success p k sa s r t Run) as [raw [Read [Free|Live]]].
  - destruct Free as [Base [Signal State]]; subst r t; split; [reflexivity|left].
    eexists; split; [reflexivity|unfold exactProbeAt; rewrite probe_equation,(proj2 (Z.ltb_lt _ _) Less)].
    rewrite (find_probe_read sa s raw Read),(slot_decode_free raw (locals s 6) Base),X64Words.eqb_refl; reflexivity.
  - destruct Live as [Base [key [Key [Hit|Next]]]].
    + destruct Hit as [Match [Signal State]]; subst r t; split; [reflexivity|left].
      eexists; split; [reflexivity|unfold exactProbeAt; rewrite probe_equation,(proj2 (Z.ltb_lt _ _) Less)].
      destruct (slot_decode_live raw (locals s 6) Base) as [Value Nonzero].
      rewrite (find_probe_read sa s raw Read),Value,(proj2 (eqb_false _ _) Nonzero).
      unfold probeMatch; rewrite (find_probe_key sa s key Key),Match,X64Words.eqb_refl.
      reflexivity.
    + destruct Next as [Different [Signal State]]; subst r t; split; [reflexivity|right; split; [reflexivity|]].
      unfold exactProbeAt at 1; rewrite probe_equation,(proj2 (Z.ltb_lt _ _) Less).
      destruct (slot_decode_live raw (locals s 6) Base) as [Value Nonzero].
      rewrite (find_probe_read sa s raw Read),Value,(proj2 (eqb_false _ _) Nonzero).
      unfold probeMatch; rewrite (find_probe_key sa s key Key),(proj2 (eqb_false _ _) Different).
      reflexivity.
Qed.
Print Assumptions exact_step_model.
End AguaLArenaFindModel.
