import Lake
open Lake DSL

require LemmaScript from ".pdd-kit/vendor/LemmaScript"

package insuranceClaims where
  packagesDir := ".pdd-kit/vendor/LemmaScript/.lake/packages"

@[default_target]
lean_lib Claims where
  srcDir := "src"
  roots := #[`«payout.types», `«payout.def», `«payout.proof», `«payout.test.types», `«payout.test.def», `«payout.test.proof»]
