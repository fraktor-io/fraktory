use super::*;

#[test]
fn port_pool_allocates_distinct_ports_and_releases_in_flight_on_drop() {
  let pool = PortPool::new();
  let lease_a = pool.acquire().expect("acquire port a");
  let lease_b = pool.acquire().expect("acquire port b");
  let lease_c = pool.acquire().expect("acquire port c");
  let ports: HashSet<u16> = [lease_a.port, lease_b.port, lease_c.port].into_iter().collect();
  assert_eq!(ports.len(), 3);
  assert_eq!(pool.state.lock().expect("lock").in_flight.len(), 3);

  drop(lease_a);
  assert_eq!(pool.state.lock().expect("lock").in_flight.len(), 2);

  let lease_d = pool.acquire().expect("acquire port d");
  assert!(!ports.contains(&lease_d.port), "subsequent lease should avoid reusing earlier ports");
  drop(lease_b);
  drop(lease_c);
  drop(lease_d);
  assert!(pool.state.lock().expect("lock").in_flight.is_empty());
}
