(** Lift a static execution to repeated fetch and decode from the
    current physical memory. Decoding is a separate local obligation
    for each instruction. No control-flow or reachability invariant is
    required from the caller. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import X64Words X64 X64Memory X64SetupStoreBytes
  X64CodeOverlay X64InterpOverlay.
Import ListNotations X64Words X64 X64Memory X64SetupStoreBytes X64CodeOverlay X64InterpOverlay.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64LoadedExecution.

Definition Decoder := word -> list byte -> option (instruction * nat).
Definition loadedFetch (decode : Decoder) (m : memory) (p : word) :=
  match decode p (currentBytes m p 15) with
  | Some (op,n) => Some (op,offset p n)
  | None => None
  end.

Definition Encoded (image : memory) (decode : Decoder) p i next :=
  exists bytes,
    (0 < List.length bytes <= 15)%nat /\
    BytesAt image p bytes /\ next = offset p (List.length bytes) /\
    forall suffix, decode p (bytes ++ suffix) = Some (i,List.length bytes).

Definition ImageEncoding (image : memory) (decode : Decoder) (e : executable) :=
  forall p i next, fetch e p = Some (i,next) -> Encoded image decode p i next.

Lemma loaded_fetch_agrees image decode m p i next :
  LoadedImage image m -> Encoded image decode p i next ->
  loadedFetch decode m p = Some (i,next).
Proof.
  intros Loaded [xs [[_ Width] [Bytes [After Decode]]]].
  assert (Read : BytesAt m p xs).
  { intros j b At. apply Loaded. exact (Bytes j b At). }
  destruct (current_prefix 15 m p xs Read Width) as [rest Window].
  unfold loadedFetch. now rewrite Window, Decode, After.
Qed.

Definition loadedExecute labels decode (s : state) :=
  execute (Executable labels (loadedFetch decode (dmem (machine s)))) s.

Inductive LoadedEventually labels decode (Q : state -> Prop) : state -> Prop :=
| loaded_done : forall s, Q s -> LoadedEventually labels decode Q s
| loaded_step : forall s P, All P (loadedExecute labels decode s) ->
    (forall t, P t -> LoadedEventually labels decode Q t) ->
    LoadedEventually labels decode Q s.

Definition Lifted (image : memory) (P : state -> Prop) (t : state) :=
  exists s, P s /\ StateOverlay image s t.

Theorem loaded_step_simulation image decode e P s t :
  ImageEncoding image decode e ->
  StateOverlay image s t -> step e s P ->
  All (Lifted image P) (loadedExecute (labels e) decode t).
Proof.
  intros Encoding [Same Data]. unfold step, loadedExecute, execute. cbn [fetch labels].
  destruct (fetch e (pc s)) as [[i n]|] eqn:Fetched; [|contradiction].
  pose proof (overlay_loaded _ _ _ (proj2 (proj2 (proj2 Data)))) as Loaded.
  rewrite <- Same, (loaded_fetch_agrees _ _ _ _ _ _ Loaded (Encoding _ _ _ Fetched)).
  cbn [All]. apply (interp_overlay image P (Lifted image P) (labels e) n i
    (machine s) (machine t)
    (fun x => Done (State x n)) (fun y => Done (State y n))
    (fun p x => Done (State x p)) (fun p y => Done (State y p)) Data).
  - intros x y Frame Post. exists (State x n). split; [exact Post|].
    split; [reflexivity|exact Frame].
  - intros p x y Frame Post. exists (State x p). split; [exact Post|].
    split; [reflexivity|exact Frame].
Qed.

Theorem loaded_execution image decode e (P Q : state -> Prop) s t :
  ImageEncoding image decode e ->
  (forall x y, P x -> StateOverlay image x y -> Q y) ->
  StateOverlay image s t -> Eventually e P s ->
  LoadedEventually (labels e) decode Q t.
Proof.
  intros Encoding End Frame Run. revert t Frame.
  induction Run as [s Stop|s R Step More IH]; intros t Frame.
  - apply loaded_done. exact (End s t Stop Frame).
  - eapply loaded_step; [exact (loaded_step_simulation image decode e R s t Encoding Frame Step)|].
    intros y [x [Post Related]]. exact (IH x Post y Related).
Qed.

Corollary loaded_from_hidden image decode e (P Q : state -> Prop) d p :
  ImageEncoding image decode e -> LoadedImage image (dmem d) ->
  (forall x y, P x -> StateOverlay image x y -> Q y) ->
  Eventually e P (State (hidden image d) p) ->
  LoadedEventually (labels e) decode Q (State d p).
Proof.
  intros Encoding Loaded End Run.
  eapply loaded_execution; [exact Encoding|exact End| |exact Run].
  split; [reflexivity|exact (hidden_overlay image d Loaded)].
Qed.

End X64LoadedExecution.
Print Assumptions X64LoadedExecution.loaded_step_simulation.
Print Assumptions X64LoadedExecution.loaded_execution.
