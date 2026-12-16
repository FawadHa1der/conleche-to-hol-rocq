(** Assumptions for name promotion and its installation sites. *)
From ConLeche Require Import
  AguaLPendingPromoteBracket
  AguaLPendingPromoteNames
  AguaLPendingPromoteSize
  AguaLPendingPromoteSlices
  AguaLPendingPromoteCopy
  AguaLPendingPromoteString
  AguaLPendingPromoteArms
  AguaLPendingPromoteSites.

Print Assumptions
  AguaLPendingPromoteBracket.bracket
  AguaLPendingPromoteBracket.anonymous
  AguaLPendingPromoteBracket.numeric
  AguaLPendingPromoteNames.checked
  AguaLPendingPromoteNames.confined_all
  AguaLPendingPromoteNames.frame
  AguaLPendingPromoteNames.during
  AguaLPendingPromoteSize.reached
  AguaLPendingPromoteSize.ordered
  AguaLPendingPromoteSlices.preserve
  AguaLPendingPromoteSlices.copy
  AguaLPendingPromoteCopy.from_live
  AguaLPendingPromoteCopy.copied
  AguaLPendingPromoteCopy.stores
  AguaLPendingPromoteCopy.words_safe
  AguaLPendingPromoteCopy.bytes_safe
  AguaLPendingPromoteString.string_call
  AguaLPendingPromoteArms.checked
  AguaLPendingPromoteArms.executed
  AguaLPendingPromoteArms.name_arm
  AguaLPendingPromoteSites.arms
  AguaLPendingPromoteSites.sites
  AguaLPendingPromoteSites.install.
