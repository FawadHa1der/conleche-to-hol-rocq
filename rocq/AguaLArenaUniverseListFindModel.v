(** The actual universe-list finder step refines its finite collision-safe probe;
    the physical matcher result local is proved irrelevant to the probe state. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSlots AguaLArenaProbe
  AguaLArenaFindCode AguaLArenaFindLoad AguaLArenaFindAdvance AguaLArenaFindStep AguaLArenaFindModel
  AguaLArenaUniverseListMatch AguaLArenaStringReadCode AguaLArenaUniverseListMatchCode AguaLArenaUniverseListFindCode AguaLArenaUniverseListFindCall AguaLArenaUniverseListFindStep.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSlots AguaLArenaProbe
  AguaLArenaFindCode AguaLArenaFindLoad AguaLArenaFindAdvance AguaLArenaFindStep AguaLArenaFindModel
  AguaLArenaUniverseListMatch AguaLArenaStringReadCode AguaLArenaUniverseListMatchCode AguaLArenaUniverseListFindCode AguaLArenaUniverseListFindCall AguaLArenaUniverseListFindStep.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaUniverseListFindModel.
Definition universeListProbeAt s := probe (words (heap s) (tierA 40 (locals s 0)))
  (fun i=>universeListMatchValue (heap s) (locals s 0) i (locals s 10) (locals s 11) (locals s 1)) false
  (locals s 7) (locals s 6) (locals s 2) (locals s 8) (locals s 3) (locals s 4).
Theorem universe_list_step_model p name eqName fuel s r t : lookup p eqName=Some exactLimbsEq ->
  lookup p name=Some (exactUniverseListMatch eqName) -> step p (exec p fuel) (universeListFindStep name) s=Ok (r,t) ->
  U (locals s 4)<U (locals s 2) -> heap t=heap s /\
  ((exists values,r=Returned values /\ universeListProbeAt s=values) \/
   (r=Normal /\ universeListProbeAt s=universeListProbeAt t)).
Proof.
  intros Eq Lookup Run Less; destruct (universe_list_step_success p name eqName fuel s r t Eq Lookup Run)
    as [raw [Read [Free|Live]]].
  - destruct Free as [Base [Signal State]]; subst r t; split; [reflexivity|left].
    eexists; split; [reflexivity|unfold universeListProbeAt; rewrite probe_equation,(proj2 (Z.ltb_lt _ _) Less)].
    rewrite (find_probe_read 40 s raw Read),(slot_decode_free raw (locals s 6) Base),X64Words.eqb_refl; reflexivity.
  - destruct Live as [Base [key [Key [Hit|Next]]]].
    + destruct Hit as [Match [Record [Signal State]]]; subst r t; split; [reflexivity|left].
      eexists; split; [reflexivity|unfold universeListProbeAt; rewrite probe_equation,(proj2 (Z.ltb_lt _ _) Less)].
      destruct (slot_decode_live raw (locals s 6) Base) as [Value Nonzero].
      rewrite (find_probe_read 40 s raw Read),Value,(proj2 (eqb_false _ _) Nonzero).
      unfold probeMatch; rewrite (find_probe_read 40 s raw Read),Value,(find_probe_key 40 s key Key),Match,X64Words.eqb_refl.
      cbn [orb andb]; change (universeListMatchValue (heap s) (locals s 0) (sub (sub raw (locals s 6)) (W 1))
        (locals s 10) (locals s 11) (locals s 1)=true) in Record.
      rewrite Record; reflexivity.
    + destruct Next as [Different [Signal State]]; subst r.
      assert (Memory:heap t=heap s) by (destruct State as [E|E]; rewrite E;reflexivity).
      assert (Model:universeListProbeAt t=universeListProbeAt (advanceState (decodedState s raw))) by (destruct State as [E|E]; rewrite E;reflexivity).
      split; [exact Memory|right;split;[reflexivity|rewrite Model]].
      unfold universeListProbeAt at 1; rewrite probe_equation,(proj2 (Z.ltb_lt _ _) Less).
      destruct (slot_decode_live raw (locals s 6) Base) as [Value Nonzero].
      rewrite (find_probe_read 40 s raw Read),Value,(proj2 (eqb_false _ _) Nonzero).
      unfold probeMatch; rewrite (find_probe_read 40 s raw Read),Value,(find_probe_key 40 s key Key).
      destruct Different as [Different|Different].
      * rewrite (proj2 (eqb_false _ _) Different); reflexivity.
      * change (universeListMatchValue (heap s) (locals s 0) (sub (sub raw (locals s 6)) (W 1))
          (locals s 10) (locals s 11) (locals s 1)=false) in Different.
        rewrite Different; destruct (eqb key (locals s 7)); reflexivity.
Qed.
Print Assumptions universe_list_step_model.
End AguaLArenaUniverseListFindModel.
