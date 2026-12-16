(** Eliminate the size obligation for direct returns, and localize any
    remaining violation to an actual scratch memo hit or a saved arm result
    at one of the two name sites or two expression sites. The parameters
    retain their original order, source positions, heap and fuel sequence. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle
  AguaLErecAllocMeaning AguaLEnvRec AguaLEnvRecReadback AguaLEnvPromoteFrame
  AguaLEnvPromoteCv AguaLEnvPromoteVg AguaLEnvPromoteOuter AguaLEnvPromoteInputs
  AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle
  AguaLErecAllocMeaning AguaLEnvRec AguaLEnvRecReadback
  AguaLEnvPromoteCv AguaLEnvPromoteVg AguaLEnvPromoteOuter AguaLEnvPromoteInputs.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLEnvPromoteBounds.

Local Opaque AguaCheckerSourceProgram U W invoke exec run decode encode add sub ld64 set64.

(** Keep all of the actual call boundary heaps. The names, types and
    expression lists are *singletons*, so the defaults in hd are unused. *)
Definition Trace fuel g m old c x ws k j walkFuel header expr m0 m1 middle m2 raw q :=
  exists cleared d reserved final,
    fuel = Datatypes.S k /\ k = Datatypes.S j /\ j = Datatypes.S walkFuel /\
    AguaLEnvPromoteVg.Calls k g m cleared c header x expr [d] reserved [W 0] final /\
    AguaLEnvPromoteCv.Calls j cwf (add g (W 1)) cleared raw m0 [nameField c] m1
      [q] m2 [typeField c] header /\
    Outcome m1 (countField raw) q middle /\
    nameField raw = encode (cvName (cv old)) /\
    typeField raw = encode (cvType (cv old)) /\
    valueAt m g = encode (jv old) /\
    x = [hd (W 0) x] /\
    Traced walkFuel middle (offsetField raw) (countField raw) q m2 (cvLevels (cv old)) ws.

Theorem inputs fuel g m old c x ws :
  decVG (active m) (Z.to_nat (U g)) = Some old ->
  ReturnedWords fuel g m old c x ws ->
  exists k j walkFuel header expr m0 m1 middle m2 raw q,
    Trace fuel g m old c x ws k j walkFuel header expr m0 m1 middle m2 raw q.
Proof.
  intros Input (k & cleared & header & expr & d & reserved & final & j & raw & m0 &
    names & m1 & q & m2 & types & walkFuel & middle & K & Calls & Value & J &
    Cv & Fields & L & Alloc & Walk & Length).
  pose proof Calls as Steps. destruct Steps as ([z Clear] & _ & _ & Expr & _).
  pose proof Cv as Parts. destruct Parts as (Read & Name & _ & Ty).
  pose proof (AguaLEnvPromoteFrame.keep "promote_clear" _ _ _ _ _ eq_refl
    (from_run _ _ _ _ _ _ Clear)) as Kept.
  pose proof (AguaLEnvPromoteFrame.keep "cv_rd" _ _ _ _ _ eq_refl
    (from_run _ _ _ _ _ _ Read)) as First.
  pose proof (AguaLEnvPromoteFrame.keep "promote_n" _ _ _ _ _ eq_refl
    (from_run _ _ _ _ _ _ Name)) as Second.
  cbn [heap] in Kept,First,Second.
  rewrite <- Kept in Input.
  destruct (decoded_fields _ _ _ _ _ _ Input Read) as (Nm & Tp & Slice).
  rewrite <- First, <- Second in Slice.
  destruct (allocated _ _ _ _ Alloc) as [Before Space].
  pose proof (traced _ _ _ _ _ _ _ Walk (active m1) (Z.to_nat (U (offsetField raw)))
    0%nat (cvLevels (cv old)) Slice Before (Nat.add_0_r _) Space) as Actual.
  destruct (AguaLEnvPromoteOuter.execution NRoot j cwf (nameField raw) m0 names m1 Name)
    as (kn & n & _ & Names & _).
  destruct (AguaLEnvPromoteOuter.execution ERoot j cwf (typeField raw) m2 types header Ty)
    as (kt & ty & _ & Types & _).
  destruct (AguaLEnvPromoteOuter.execution ERoot k cwf (valueAt m g) header x expr Expr)
    as (ke & e & _ & X & _).
  subst names types x c.
  exists k,j,walkFuel,header,expr,m0,m1,middle,m2,raw,q,cleared,d,reserved,final.
  split; [exact K|]. split; [exact J|]. split; [exact L|].
  split; [exact Calls|]. split; [exact Cv|]. split; [exact Alloc|].
  split; [exact Nm|]. split; [exact Tp|]. split; [exact Value|].
  split; [reflexivity|exact Actual].
Qed.

Definition CallsOn old c x ws k j walkFuel header expr m0 m1 middle m2 raw q :=
  run AguaCheckerSourceProgram j "promote_n" [cwf;encode (cvName (cv old))] m0 =
    Ok ([nameField c],m1) /\
  Traced walkFuel middle (offsetField raw) (countField raw) q m2 (cvLevels (cv old)) ws /\
  run AguaCheckerSourceProgram j "promote_e" [cwf;encode (cvType (cv old))] m2 =
    Ok ([typeField c],header) /\
  run AguaCheckerSourceProgram k "promote_e" [cwf;encode (jv old)] header =
    Ok ([hd (W 0) x],expr).

Lemma sites fuel g m old c x ws k j walkFuel header expr m0 m1 middle m2 raw q :
  Trace fuel g m old c x ws k j walkFuel header expr m0 m1 middle m2 raw q ->
  CallsOn old c x ws k j walkFuel header expr m0 m1 middle m2 raw q.
Proof.
  intros (cleared & d & reserved & final & _ & _ & _ & Calls & Cv & _ &
    Name & Ty & Value & X & ListCalls).
  destruct Calls as (_ & _ & _ & Expr & _).
  destruct Cv as (_ & N & _ & T).
  rewrite Name in N. rewrite Ty in T. rewrite Value in Expr.
  split; [exact N|]. split; [exact ListCalls|]. split; [exact T|].
  rewrite <- X. exact Expr.
Qed.

(** Any failing parameter has an exact position in this inductive
    trace. Each preceding step consumes one unit of interpreter budget. *)
Definition Oversized d fuel h m w t :=
  exists k, fuel = Datatypes.S k /\
    run AguaCheckerSourceProgram fuel (promote d) [cwf;h] m = Ok ([w],t) /\
    hmodulus <= U w /\ Scratch d k cwf h m w t.

Inductive ParameterFault : nat -> mem -> word -> word -> word -> mem ->
                           list (handle NameKind) -> list word -> Prop :=
| hit k m o len q h hs w after final ws :
    X64Words.eqb len (W 0) = false ->
    ld64 m (tier0 136) o = Ok (encode h) ->
    Oversized NRoot k (encode h) m w after ->
    bound q (words after (tier0 136)) = true ->
    Traced k (set64 after (tier0 136) q w) (add o (W 1)) (sub len (W 1))
      (add q (W 1)) final hs ws ->
    ParameterFault (Datatypes.S k) m o len q final (h::hs) (w::ws)
| later k m o len q h hs w after final ws :
    X64Words.eqb len (W 0) = false ->
    ld64 m (tier0 136) o = Ok (encode h) ->
    run AguaCheckerSourceProgram k "promote_n" [cwf;encode h] m = Ok ([w],after) ->
    U w < hmodulus ->
    bound q (words after (tier0 136)) = true ->
    ParameterFault k (set64 after (tier0 136) q w) (add o (W 1)) (sub len (W 1))
      (add q (W 1)) final hs ws ->
    ParameterFault (Datatypes.S k) m o len q final (h::hs) (w::ws).

Lemma classify d fuel kind (h : handle kind) m w t :
  run AguaCheckerSourceProgram fuel (promote d) [cwf;encode h] m = Ok ([w],t) ->
  U w < hmodulus \/ Oversized d fuel (encode h) m w t.
Proof.
  intro Run.
  destruct (AguaLEnvPromoteOuter.execution _ _ _ _ _ _ _ Run)
    as (k & v & Fuel & Vs & _ & Path). injection Vs as Eq. subst v.
  destruct Path as [[_ [Direct _]]|ScratchPath].
  - left. rewrite Direct. apply bounded.
  - destruct (Z.lt_ge_cases (U w) hmodulus) as [Small|Large]; [left; exact Small|].
    right. exists k. split; [exact Fuel|]. split; [exact Run|]. split; [lia|exact ScratchPath].
Qed.

Lemma classify_list k m o len q t hs ws :
  Traced k m o len q t hs ws ->
  Forall (fun w => U w < hmodulus) ws \/ ParameterFault k m o len q t hs ws.
Proof.
  intro ListCalls. induction ListCalls as [k m o len q Empty|
    k m o len q h hs w after final ws Nonempty Read Run Room Tail IH].
  - left. constructor.
  - destruct (classify NRoot _ _ _ _ _ _ Run) as [Small|Fault].
    + destruct IH as [Rest|Rest].
      * left. constructor; assumption.
      * right. exact (later _ _ _ _ _ _ _ _ _ _ _ Nonempty Read Run Small Room Rest).
    + right. exact (hit _ _ _ _ _ _ _ _ _ _ _ Nonempty Read Fault Room Tail).
Qed.

Definition Violation fuel g m old c x ws :=
  exists k j walkFuel header expr m0 m1 middle m2 raw q,
    Trace fuel g m old c x ws k j walkFuel header expr m0 m1 middle m2 raw q /\
    (Oversized NRoot j (encode (cvName (cv old))) m0 (nameField c) m1 \/
     ParameterFault walkFuel middle (offsetField raw) (countField raw) q m2
       (cvLevels (cv old)) ws \/
     Oversized ERoot j (encode (cvType (cv old))) m2 (typeField c) header \/
     Oversized ERoot k (encode (jv old)) header (hd (W 0) x) expr).

Theorem resolution fuel g m old c x ws :
  decVG (active m) (Z.to_nat (U g)) = Some old ->
  ReturnedWords fuel g m old c x ws ->
  Fits c x ws \/ Violation fuel g m old c x ws.
Proof.
  intros Input Returned.
  destruct (inputs _ _ _ _ _ _ _ Input Returned)
    as (k & j & walkFuel & header & expr & m0 & m1 & middle & m2 & raw & q & Path).
  destruct (sites _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path) as (N & Walk & T & E).
  assert (Failed :
    (Oversized NRoot j (encode (cvName (cv old))) m0 (nameField c) m1 \/
     ParameterFault walkFuel middle (offsetField raw) (countField raw) q m2
       (cvLevels (cv old)) ws \/
     Oversized ERoot j (encode (cvType (cv old))) m2 (typeField c) header \/
     Oversized ERoot k (encode (jv old)) header (hd (W 0) x) expr) ->
     Violation fuel g m old c x ws).
  { intro Fault. exists k,j,walkFuel,header,expr,m0,m1,middle,m2,raw,q. exact (conj Path Fault). }
  destruct (classify NRoot _ _ _ _ _ _ N) as [Nm|F]; [|right; apply Failed; left; exact F].
  destruct (classify_list _ _ _ _ _ _ _ _ Walk) as [Ls|F]; [|right; apply Failed; right; left; exact F].
  destruct (classify ERoot _ _ _ _ _ _ T) as [Ty|F]; [|right; apply Failed; right; right; left; exact F].
  destruct (classify ERoot _ _ _ _ _ _ E) as [Val|F]; [|right; apply Failed; right; right; right; exact F].
  left. exact (conj Nm (conj Ty (conj Ls Val))).
Qed.

Definition Persistent old :=
  persistent (cvName (cv old)) = true /\
  Forall (fun h => persistent h = true) (cvLevels (cv old)) /\
  persistent (cvType (cv old)) = true /\ persistent (jv old) = true.

Lemma unchanged d fuel kind (h : handle kind) m w t :
  persistent h = true ->
  run AguaCheckerSourceProgram fuel (promote d) [cwf;encode h] m = Ok ([w],t) ->
  w = encode h.
Proof.
  intros P Run.
  destruct (direct_run d _ _ _ _ _ _ (tier_zero _ _ P) Run) as [Out _].
  injection Out as Eq. exact Eq.
Qed.

Lemma unchanged_list k m o len q t hs ws :
  Traced k m o len q t hs ws ->
  Forall (fun h => persistent h = true) hs ->
  Forall (fun w => U w < hmodulus) ws /\ map (@decode NameKind) ws = hs.
Proof.
  intro ListCalls. induction ListCalls as [k m o len q Empty|
    k m o len q h hs w after final ws Nonempty Read Run Room Tail IH]; intro P.
  - split; [constructor|reflexivity].
  - apply Forall_cons_iff in P as [Head Rest]. destruct (IH Rest) as [Small Same].
    rewrite (unchanged NRoot _ _ _ _ _ _ Head Run).
    split; [constructor; [apply bounded|exact Small]|].
    cbn [map]. rewrite decode_encode, Same. reflexivity.
Qed.

Theorem direct_fits fuel g m old c x ws :
  decVG (active m) (Z.to_nat (U g)) = Some old ->
  ReturnedWords fuel g m old c x ws ->
  Persistent old ->
  Fits c x ws /\ promotedGroup (vgKind old) (map (@decode NameKind) ws) c x = old.
Proof.
  intros Input Returned (PName & PList & PTy & PVal).
  destruct (inputs _ _ _ _ _ _ _ Input Returned)
    as (k & j & walkFuel & header & expr & m0 & m1 & middle & m2 & raw & q & Path).
  destruct (sites _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path) as (N & Walk & T & E).
  destruct (unchanged_list _ _ _ _ _ _ _ _ Walk PList) as [Small Same].
  unfold Fits, promotedGroup.
  rewrite (unchanged NRoot _ _ _ _ _ _ PName N), (unchanged ERoot _ _ _ _ _ _ PTy T),
    (unchanged ERoot _ _ _ _ _ _ PVal E).
  split.
  - split; [apply bounded|]. split; [apply bounded|]. split; [exact Small|apply bounded].
  - rewrite !decode_encode, Same. destruct old as [vk [nm ls ty] val]. reflexivity.
Qed.

End AguaLEnvPromoteBounds.
Print Assumptions AguaLEnvPromoteBounds.resolution.
Print Assumptions AguaLEnvPromoteBounds.direct_fits.
