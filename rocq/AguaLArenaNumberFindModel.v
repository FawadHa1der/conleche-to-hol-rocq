(** The actual numeric-name step implements the independently defined finite
    fingerprint probe. Hash collisions advance unless both records agree. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSlots AguaLArenaProbe
  AguaLArenaFindCode AguaLArenaFindLoad AguaLArenaFindAdvance AguaLArenaFindStep AguaLArenaFindModel
  AguaLArenaNameNumberRelation AguaLArenaNumberFindCode AguaLArenaNumberFindStep.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSlots AguaLArenaProbe
  AguaLArenaFindCode AguaLArenaFindLoad AguaLArenaFindAdvance AguaLArenaFindStep AguaLArenaFindModel
  AguaLArenaNameNumberRelation AguaLArenaNumberFindCode AguaLArenaNumberFindStep.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNumberFindModel.
Definition numberProbeAt s := probe (words (heap s) (tierA 38 (locals s 0)))
  (nameNumberMatch (heap s) (locals s 0) (locals s 10) (locals s 11)) false
  (locals s 7) (locals s 6) (locals s 2) (locals s 8) (locals s 3) (locals s 4).
Theorem number_step_model p k s r t : step p k numberFindStep s=Ok (r,t) ->
  U (locals s 4)<U (locals s 2) -> heap t=heap s /\
  ((exists values,r=Returned values /\ numberProbeAt s=values) \/
   (r=Normal /\ numberProbeAt s=numberProbeAt t)).
Proof.
  intros Run Less; destruct (number_step_success p k s r t Run) as [raw [Read [Free|Live]]].
  - destruct Free as [Base [Signal State]]; subst r t; split; [reflexivity|left].
    eexists; split; [reflexivity|unfold numberProbeAt; rewrite probe_equation,(proj2 (Z.ltb_lt _ _) Less)].
    rewrite (find_probe_read 38 s raw Read),(slot_decode_free raw (locals s 6) Base),X64Words.eqb_refl; reflexivity.
  - destruct Live as [Base [key [Key [Hit|Next]]]].
    + destruct Hit as [Match [Record [Signal State]]]; subst r t; split; [reflexivity|left].
      eexists; split; [reflexivity|unfold numberProbeAt; rewrite probe_equation,(proj2 (Z.ltb_lt _ _) Less)].
      destruct (slot_decode_live raw (locals s 6) Base) as [Value Nonzero].
      rewrite (find_probe_read 38 s raw Read),Value,(proj2 (eqb_false _ _) Nonzero).
      unfold probeMatch; rewrite (find_probe_read 38 s raw Read),Value,(find_probe_key 38 s key Key),Match,X64Words.eqb_refl.
      cbn [orb andb]; fold (numberMatchAt s raw); rewrite Record; reflexivity.
    + destruct Next as [Different [Signal State]]; subst r t; split; [reflexivity|right; split; [reflexivity|]].
      unfold numberProbeAt at 1; rewrite probe_equation,(proj2 (Z.ltb_lt _ _) Less).
      destruct (slot_decode_live raw (locals s 6) Base) as [Value Nonzero].
      rewrite (find_probe_read 38 s raw Read),Value,(proj2 (eqb_false _ _) Nonzero).
      unfold probeMatch; rewrite (find_probe_read 38 s raw Read),Value,(find_probe_key 38 s key Key).
      destruct Different as [Different|Different].
      * rewrite (proj2 (eqb_false _ _) Different); reflexivity.
      * fold (numberMatchAt s raw); rewrite Different; destruct (eqb key (locals s 7)); reflexivity.
Qed.
Print Assumptions number_step_model.
End AguaLArenaNumberFindModel.
