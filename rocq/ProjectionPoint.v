(** The primitive projections fix the proof point, as in TupleTower.projS_pt.
    This small interface supplements the legacy SetTheory class without
    introducing a new object-theory premise at the primitive-core instance. *)
From ConLeche Require Import Primitive SetTheory CoreBridge.
Set Implicit Arguments.
Class ProjectionPoint {V : Type} (ST : SetTheory V) := {
  sfst_pt : @sfst V ST (@pt V ST)=@pt V ST;
  ssnd_pt : @ssnd V ST (@pt V ST)=@pt V ST
}.
Section Core.
Context {V : Type} (C : P.Ops V) (M : P.Meta V) (H : P.Laws C).
Theorem core_sfst_pt : P.sfst C M (P.pt C M)=P.pt C M.
Proof.
  unfold P.sfst; destruct (P.decide M (exists a b, P.pt C M=P.kpair C a b)) as [[a [b h]]|h].
  - exfalso; exact (P.pt_ne_kpair M H a b h).
  - reflexivity.
Qed.
Theorem core_ssnd_pt : P.ssnd C M (P.pt C M)=P.pt C M.
Proof.
  unfold P.ssnd; destruct (P.decide M (exists a b, P.pt C M=P.kpair C a b)) as [[a [b h]]|h].
  - exfalso; exact (P.pt_ne_kpair M H a b h).
  - reflexivity.
Qed.
#[export] Instance from_core : ProjectionPoint (fromCore C M H).
Proof. constructor; [exact core_sfst_pt|exact core_ssnd_pt]. Qed.
End Core.
Theorem field_pt {V : Type} `{ST : SetTheory V} `{PP : @ProjectionPoint V ST} : forall i, field i pt=pt.
Proof. induction i; cbn [field]; [apply sfst_pt|rewrite ssnd_pt; exact IHi]. Qed.
Print Assumptions from_core.
