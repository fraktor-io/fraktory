use super::*;

#[test]
fn evaluate_tag_site_skips_test_target_probe_when_prerequisite_fails() {
  for (artifact, path_admitted, in_comment, on_running_test, expected) in [
    (None, true, true, true, TagSiteVerdict::UnknownType),
    (Some(ArtifactKind::Impl), true, true, false, TagSiteVerdict::Valid),
    (Some(ArtifactKind::Utest), false, true, true, TagSiteVerdict::Misplaced),
    (Some(ArtifactKind::Utest), true, false, true, TagSiteVerdict::NotInComment),
    (Some(ArtifactKind::Utest), true, true, false, TagSiteVerdict::NotOnRunningTest),
  ] {
    let mut probed = false;
    let verdict = evaluate_tag_site(artifact, path_admitted, in_comment, on_running_test, || {
      probed = true;
      true
    });
    assert_eq!(verdict, expected);
    assert!(!probed, "test-target probe must not run for {expected:?}");
  }

  let mut probed = false;
  let verdict = evaluate_tag_site(Some(ArtifactKind::Utest), true, true, true, || {
    probed = true;
    false
  });
  assert_eq!(verdict, TagSiteVerdict::NotCompiledByTestTarget);
  assert!(probed, "test-target probe must run when utest prerequisites pass");
}
